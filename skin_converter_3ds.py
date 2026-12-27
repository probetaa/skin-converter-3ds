#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Skin Converter 3DS
==================
Convierte una skin de Minecraft (.png) en una textura .3dst para
"Minecraft: New Nintendo 3DS Edition" y la deja en la ruta que usa
LayeredFS de Luma3DS.

Formato .3dst (todos los enteros son uint32 little-endian)
----------------------------------------------------------
    0x00  char[4]  magic "3DST"
    0x04  uint32   modo / versión          (siempre 3)
    0x08  uint32   formato de textura      (0 = RGBA8)
    0x0C  uint32   ancho en memoria        (potencia de 2)
    0x10  uint32   alto en memoria         (potencia de 2)
    0x14  uint32   ancho de la imagen
    0x18  uint32   alto de la imagen
    0x1C  uint32   niveles de mipmap       (1 = solo la imagen base)
    0x20  datos de píxeles

El formato no guarda el tamaño de los datos: se deduce del ancho, el alto y
el formato. Una skin de 64x64 en RGBA8 ocupa 32 + 64*64*4 = 16416 bytes.

Píxeles: cada uno se guarda como A, B, G, R (el entero 0xRRGGBBAA en
little-endian). La imagen se divide en bloques de 8x8 y, dentro de cada
bloque, los píxeles siguen el orden Morton (curva Z) de la GPU PICA200.
La primera fila almacenada es la inferior, de ahí el volteo vertical.

Añadir o reemplazar
-------------------
Reemplazar escribe encima de una textura del paquete PVP_Warriors. Añadir
guarda la textura con un nombre nuevo en el paquete "Base" (el estándar) y la
registra en su lista de skins, "skindefs.bjson" (JSON binario del juego).

Mod 1.10 (NuMC3DS)
------------------
El mod no lee "skindefs.bjson", sino un "skins.json" por paquete, y admite
paquetes propios en "SD:/Minecraft 3DS/SkinPacks/<paquete>/". Es el modo
"Paquete mod 1.10"; no depende de la región.

Dependencias:  pip install pillow customtkinter
"""

from __future__ import annotations

import base64
import ctypes
import hashlib
import io
import json
import locale
import math
import os
import re
import runpy
import ssl
import struct
import subprocess
import sys
import threading
import tkinter as tk
import unicodedata
import urllib.error
import urllib.request
import webbrowser
import zipfile
from dataclasses import dataclass
from pathlib import Path
from tkinter import colorchooser, ttk
from tkinter import filedialog as tk_filedialog
from tkinter import messagebox as tk_messagebox
from xml.sax.saxutils import escape

import customtkinter as ctk
from PIL import Image, ImageDraw, ImageOps, ImageTk

APP_NAME = "Skin Converter 3DS"
APP_VERSION = "1.5.0"

# Actualizaciones: se leen de la última «release» de este repositorio.
UPDATE_REPO = "probetaa/skin-converter-3ds"
UPDATE_URL = f"https://github.com/{UPDATE_REPO}/releases/latest/download/"
UPDATE_LIST = "update.json"
UPDATE_CODE = "skin_converter_3ds.py"
RUNTIME = 1  # sube solo si hace falta volver a descargar el programa completo

# ---------------------------------------------------------------------------
# Constantes del formato .3dst
# ---------------------------------------------------------------------------
MAGIC = b"3DST"
HEADER = struct.Struct("<4s7I")
MODE = 3
FORMAT_RGBA8 = 0
MIP_LEVELS = 1
SKIN_SIZE = 64

# ---------------------------------------------------------------------------
# Rutas y nombres de archivo del juego
# ---------------------------------------------------------------------------
REGIONS = {
    "América (US)": "00040000001B8700",
    "Europa (EU)": "000400000017CA00",
    "Japón (JP)": "000400000017FD00",
}
SKINPACKS_PATH = ("romfs", "resourcepacks", "skins", "skinpacks")
PACK_REPLACE = "PVP_Warriors"
PACK_ADD = "Base"
SKINDEFS = "skindefs.bjson"

PACKS_DIR = ("Minecraft 3DS", "SkinPacks")
PACK_LIST = "skins.json"
PACK_MAX = 60  # el paquete más grande que trae el mod

MODE_PACK = "Paquete mod 1.10"
MODE_ADD = "Añadir al estándar"
MODE_REPLACE = "Reemplazar"

MODEL_STEVE = "steve"
MODEL_ALEX = "alex"
MODEL_CUSTOM = "custom"
MODEL_FILES = {
    MODEL_STEVE: "tundra_stray.3dst",
    MODEL_ALEX: "Forest_Tamer_Slim.3dst",
}


GEOMETRY = {
    MODEL_STEVE: "geometry.humanoid.custom",
    MODEL_ALEX: "geometry.humanoid.customSlim",
}
RESERVED_IDS = {"alex", "steve", "dummy"}


def skin_entry(name: str, file_id: str, model: str, kind: str = "Free") -> dict:
    """Entrada de skindefs.bjson para una textura del paquete Base."""
    path = f"skinpacks/{PACK_ADD}/{file_id}"
    return {"name": name, "id": path, "geometry": GEOMETRY[model],
            "texture": path, "type": kind}


def default_skindefs() -> dict:
    """Lista del paquete Base cuando la SD todavía no tiene una modificada."""
    return {
        "geometry": "skinpacks/skins.json",
        "skins": [
            skin_entry("Alex", "alex", MODEL_ALEX),
            skin_entry("Steve", "steve", MODEL_STEVE),
            skin_entry("Dummy", "dummy", MODEL_STEVE, "Custom"),
        ],
    }


class SkinError(Exception):
    """Error que se puede mostrar tal cual al usuario."""


# ===========================================================================
# 0. Idioma
# ===========================================================================
#
# El código está escrito en español y cada texto se traduce al mostrarlo. En
# las claves, {nombre} acepta cualquier texto; si empieza por «t_», ese trozo
# también se traduce, y {n}, {m}, {k} e {i} solo aceptan números.

ENGLISH = {
    # Botones y etiquetas
    "América (US)": "America (US)",
    "Europa (EU)": "Europe (EU)",
    "Japón (JP)": "Japan (JP)",
    "Paquete mod 1.10": "Mod 1.10 pack",
    "Añadir al estándar": "Add to standard",
    "Reemplazar": "Replace",
    "Versión {v}": "Version {v}",
    "Actualizar a {v}": "Update to {v}",
    "Buscando…": "Checking…",
    "Descargando…": "Downloading…",
    "Lista al reiniciar": "Ready on restart",
    "Cargar skin o ZIP": "Load skin or ZIP",
    "Cargar carpeta": "Load folder",
    "Dibujar o editar skin": "Draw or edit skin",
    "Anterior": "Previous",
    "Siguiente": "Next",
    "Buscar": "Search",
    "Buscar {n}/{m}": "Search {n}/{m}",
    "Qué hacer con la skin": "What to do with the skin",
    "Modelo de brazos": "Arm model",
    "Otro archivo": "Other file",
    "Nombre de la skin": "Skin name",
    "Archivo a reemplazar": "File to replace",
    "Nombre del paquete": "Pack name",
    "Mi PNG ya está volteado": "My PNG is already flipped",
    "Región del juego": "Game region",
    "Destino": "Destination",
    "Detectar SD": "Detect SD",
    "Elegir carpeta…": "Choose folder…",
    "Skins en la SD…": "Skins on SD…",
    "Guardar .3dst…": "Save .3dst…",
    "Guardar PNG…": "Save PNG…",
    "Crear icono": "Create icon",
    "Exportar directo a SD / Carpeta": "Export to SD / Folder",
    "Exportar {n} skin a SD / Carpeta": "Export {n} skin to SD / Folder",
    "Exportar {n} skins a SD / Carpeta": "Export {n} skins to SD / Folder",
    "Exportar {n} skins en {m} paquetes": "Export {n} skins in {m} packs",
    "Carga una skin para verla.": "Load a skin to see it.",
    "Arrastra para girarla.": "Drag to rotate it.",
    "No hay SD detectada; se preguntará al exportar.": "No SD detected; you'll be asked when exporting.",
    "Escribe un archivo que ya exista en PVP_Warriors. El juego decide el tipo de brazos según la skin que reemplaces.":
        "Type a file that already exists in PVP_Warriors. The game picks the arm type from the skin you replace.",
    "La skin parece Slim (3px): con brazos de 4px se verán franjas vacías.":
        "This skin looks Slim (3px): 4px arms will show empty stripes.",
    "La skin parece Normal (4px): con brazos de 3px la textura quedará desplazada.":
        "This skin looks Normal (4px): 3px arms will shift the texture.",
    "El modelo elegido coincide con la skin.": "The chosen model matches the skin.",
    "Mis Skins": "My Skins",
    "Mi skin": "My skin",
    "Skin": "Skin",
    # Listas
    "Elegir skins": "Choose skins",
    "Exportar": "Export",
    "Brazos": "Arms",
    "Sí": "Yes",
    "Marcar todo": "Check all",
    "Quitar todo": "Uncheck all",
    "{n} de {m}": "{n} of {m}",
    "Skins en la SD · {t_donde}": "Skins on SD · {t_donde}",
    "estándar, {t_region}": "standard, {t_region}",
    "Quitar": "Remove",
    "  {nombre}  (falta la textura)": "  {nombre}  (texture missing)",
    "{n} añadidas": "{n} added",
    "Selecciona primero una o más skins. Con Ctrl o Mayús puedes elegir varias.":
        "Select one or more skins first. Hold Ctrl or Shift to pick several.",
    "¿Quitar {n} de la SD?": "Remove {n} from the SD?",
    "Se borrarán de la SD; tus PNG no se tocan.": "They will be deleted from the SD; your PNGs stay untouched.",
    "¿Dónde guardo los PNG?": "Where should the PNGs go?",
    "PNG guardados: {n}.": "PNGs saved: {n}.",
    "No se pudieron convertir: {x}": "Could not convert: {x}",
    "Nombrar paquetes": "Name your packs",
    "Son {n} skins: salen {m} paquetes de hasta {k}. Ponle nombre a cada uno:":
        "{n} skins make {m} packs of up to {k}. Give each one a name:",
    "{i}. {n} skins: {a} a {b}": "{i}. {n} skins: {a} to {b}",
    "Cancelar": "Cancel",
    "El nombre «{x}» está repetido. Cada paquete necesita uno distinto.":
        "The name “{x}” is used twice. Each pack needs a different one.",
    # Editor
    "Editor de skins": "Skin editor",
    "Lápiz": "Pencil",
    "Borrador": "Eraser",
    "Cubeta": "Bucket",
    "Cuentagotas": "Eyedropper",
    "Voltear": "Flip",
    "Liso": "Plain",
    "Ruido": "Noise",
    "Tela": "Cloth",
    "Rayas": "Stripes",
    "Cuadros": "Checks",
    "Degradado": "Gradient",
    "Grosor": "Size",
    "Espejo": "Mirror",
    "Voltear todo": "Flip all",
    "Pinta aquí o directamente sobre el modelo.": "Paint here or directly on the model.",
    "Ver capa exterior": "Show outer layer",
    "Más colores…": "More colors…",
    "Deshacer": "Undo",
    "Rehacer": "Redo",
    "Nueva": "New",
    "Abrir…": "Open…",
    "Guardar PNG": "Save PNG",
    "Guardar .3dst": "Save .3dst",
    "Usar en el programa": "Use in the app",
    "Cabeza": "Head",
    "Torso": "Body",
    "Brazo derecho": "Right arm",
    "Brazo izquierdo": "Left arm",
    "Pierna derecha": "Right leg",
    "Pierna izquierda": "Left leg",
    "{t_parte}, frente": "{t_parte}, front",
    "{t_parte}, atrás": "{t_parte}, back",
    "{t_parte}, lado derecho": "{t_parte}, right side",
    "{t_parte}, lado izquierdo": "{t_parte}, left side",
    "{t_parte}, arriba": "{t_parte}, top",
    "{t_parte}, abajo": "{t_parte}, bottom",
    "{t_cara} (capa exterior)": "{t_cara} (outer layer)",
    "{t_cara}. Clic: a lo ancho; derecho: a lo alto.": "{t_cara}. Click: flip sideways; right: upside down.",
    "El juego no usa esta zona.": "The game doesn't use this area.",
    "Arrastra el fondo o usa clic derecho para girar.": "Drag the background or right-click to rotate.",
    "Elige un color": "Choose a color",
    "Hay cambios sin guardar. ¿Descartarlos?": "You have unsaved changes. Discard them?",
    "Abrir skin": "Open skin",
    "Guardar skin": "Save skin",
    "Guardado: {x}": "Saved: {x}",
    "Lista en el programa, ya puedes exportarla.": "Ready in the app, you can export it now.",
    "hecha en el editor": "made in the editor",
    # Carga
    "reducida a {x}": "scaled down to {x}",
    "tamaño no múltiplo de 64, revisa el resultado": "size isn't a multiple of 64, check the result",
    "clásica convertida a 64x64": "classic skin converted to 64x64",
    "Cargadas: {n}.": "Loaded: {n}.",
    "Omitidas: {n}": "Skipped: {n}",
    "Repetidas, sin marcar para exportar: {n}": "Duplicates, unchecked for export: {n}",
    "{x} es igual a {y}": "{x} is the same as {y}",
    "… y {n} más": "… and {n} more",
    "{x}.png: {t_motivo}": "{x}.png: {t_motivo}",
    "No encontré skins válidas (.png) ahí.": "No valid skins (.png) found there.",
    "Elige una skin o un ZIP": "Choose a skin or a ZIP",
    "Elige la carpeta con tus skins": "Choose the folder with your skins",
    "Todos los archivos": "All files",
    "Textura 3DST": "3DST texture",
    "Imagen PNG": "PNG image",
    "No se encontró el archivo.": "File not found.",
    "El archivo no es un PNG válido o está dañado.": "The file isn't a valid PNG or is damaged.",
    "La imagen mide {x} y no tiene proporciones de skin.": "The image is {x}, which isn't a skin shape.",
    "Usa 64x64, 64x32 o una versión HD como 128x128.": "Use 64x64, 64x32 or an HD version such as 128x128.",
    "La imagen mide {x}; el ancho mínimo es de 64 píxeles.": "The image is {x}; the minimum width is 64 pixels.",
    "El ancho y el alto deben ser potencias de 2 (mínimo 8).": "Width and height must be powers of 2 (minimum 8).",
    "El archivo .3dst está incompleto.": "The .3dst file is incomplete.",
    "No es un .3dst RGBA8 compatible.": "This isn't a compatible RGBA8 .3dst.",
    "Faltan datos de píxeles en el .3dst.": "The .3dst is missing pixel data.",
    "El archivo BJSON está dañado o no es compatible ({t_x}).": "The BJSON file is damaged or not supported ({t_x}).",
    "archivo incompleto": "incomplete file",
    "faltan elementos": "missing items",
    "tipo desconocido {n}": "unknown type {n}",
    "El ZIP contiene imágenes demasiado grandes para ser skins.": "The ZIP contains images too large to be skins.",
    "No se pudo leer el ZIP. Puede estar dañado o tener contraseña.": "Could not read the ZIP. It may be damaged or password-protected.",
    # Nombres
    "Escribe un nombre para el archivo personalizado.": "Type a name for the custom file.",
    "El nombre no puede contener ninguno de estos caracteres: {x}": "The name can't contain any of these characters: {x}",
    "«{x}» es un nombre reservado de Windows.": "“{x}” is a name reserved by Windows.",
    "Escribe un nombre para la skin nueva (letras o números).": "Type a name for the new skin (letters or numbers).",
    "El nombre es demasiado largo (máximo 40 caracteres).": "The name is too long (40 characters maximum).",
    "«{x}» ya lo usa el juego. Elige otro nombre.": "“{x}” is already used by the game. Choose another name.",
    "Escribe un nombre para el paquete (letras o números).": "Type a name for the pack (letters or numbers).",
    "El nombre del paquete es demasiado largo (máximo 40 caracteres).": "The pack name is too long (40 characters maximum).",
    # Disco y SD
    "No se pudo escribir en:": "Could not write to:",
    "Comprueba que haya espacio libre y que la SD no tenga activada la pestaña de bloqueo.":
        "Check that there is free space and that the SD's lock switch is off.",
    "El archivo guardado no coincide con el generado. Revisa la tarjeta SD.":
        "The saved file doesn't match the generated one. Check the SD card.",
    "No se pudo leer:": "Could not read:",
    "No se pudo leer {x}: {y}": "Could not read {x}: {y}",
    "No reconozco la estructura de:": "Unrecognized structure in:",
    "No se modificó nada.": "Nothing was changed.",
    "No se pudo borrar: {x}": "Could not delete: {x}",
    "SD detectada.": "SD detected.",
    "Hay varias SD de 3DS conectadas; usa «Elegir carpeta…».": "Several 3DS SD cards are connected; use “Choose folder…”.",
    "No encontré una SD de 3DS. Ábrela en el administrador de archivos y vuelve a intentarlo, o usa «Elegir carpeta…».":
        "No 3DS SD card found. Open it in your file manager and try again, or use “Choose folder…”.",
    "Elige la raíz de la tarjeta SD (o cualquier carpeta)": "Choose the root of the SD card (or any folder)",
    "Todavía no hay skins añadidas en:": "No skins have been added yet in:",
    "Para ver otro paquete, escribe su nombre en «Nombre del paquete»:": "To see another pack, type its name in “Pack name”:",
    # Exportar
    "Ya existe {x} en esa ruta. ¿Reemplazarlo?": "{x} already exists there. Replace it?",
    "Guardado y verificado:": "Saved and verified:",
    "Skin exportada:": "Skin exported:",
    "En la consola, activa «Enable game patching» en Luma3DS (mantén SELECT al encender) y elige en el juego la skin reemplazada del paquete PVP Warriors.":
        "On the console, turn on “Enable game patching” in Luma3DS (hold SELECT while powering on) and choose the replaced skin from the PVP Warriors pack in the game.",
    "El paquete «{x}» ya tiene skins y quedaría con {n}; el máximo es {m}. Usa otro nombre o quita algunas en «Skins en la SD…».":
        "The pack “{x}” already has skins and would end up with {n}; the maximum is {m}. Use another name or remove some in “Skins on SD…”.",
    "Ya están en la lista ({n}): {x}": "Already in the list ({n}): {x}",
    "¿Actualizarlas?": "Update them?",
    "Guardando {n} de {m}…": "Saving {n} of {m}…",
    "1 skin guardada y verificada": "1 skin saved and verified",
    "{n} skins guardadas y verificadas": "{n} skins saved and verified",
    "1 skin guardada y verificada.": "1 skin saved and verified.",
    "{n} skins guardadas y verificadas.": "{n} skins saved and verified.",
    "{t_x} en:": "{t_x} in:",
    "En el juego, con el mod 1.10, busca: {x}.": "In the game, with the 1.10 mod, look for: {x}.",
    "Activa «Enable game patching» en Luma3DS y búscalas en el paquete estándar, junto a Steve y Alex. Con el mod 1.10 esto no funciona: usa el modo de paquete.":
        "Turn on “Enable game patching” in Luma3DS and look for them in the standard pack, next to Steve and Alex. This doesn't work with the 1.10 mod: use pack mode instead.",
    "Copia las carpetas completas, con su lista incluida. Para quitar alguna skin, usa «Skins en la SD…».":
        "Copy the whole folders, including their list file. To remove a skin, use “Skins on SD…”.",
    "PNG guardado:": "PNG saved:",
    "Listo: busca «{x}» en el menú de aplicaciones.": "Done: look for “{x}” in the applications menu.",
    "Si mueves o renombras el programa, vuelve a crear el icono.": "If you move or rename the app, create the icon again.",
    # Actualizaciones
    "La actualización tiene un número de versión no válido.": "The update has an invalid version number.",
    "La descarga no es segura (no usa HTTPS).": "The download isn't secure (not HTTPS).",
    "Todavía no hay actualizaciones publicadas.": "No updates have been published yet.",
    "El servidor respondió con el error {n}.": "The server answered with error {n}.",
    "No se pudo conectar. Revisa tu internet.": "Could not connect. Check your internet.",
    "La descarga es más grande de lo esperado.": "The download is larger than expected.",
    "Los datos de la actualización no son válidos.": "The update information isn't valid.",
    "La descarga llegó dañada o incompleta. No se instaló nada.": "The download was damaged or incomplete. Nothing was installed.",
    "La versión descargada no es la anunciada. No se instaló nada.": "The downloaded version isn't the announced one. Nothing was installed.",
    "La actualización tiene un error. No se instaló nada.": "The update has an error. Nothing was installed.",
    "Error inesperado: {x}": "Unexpected error: {x}",
    "Ya tienes la última versión ({v}).": "You already have the latest version ({v}).",
    "La versión {v} necesita descargar el programa completo.": "Version {v} requires downloading the full app.",
    "¿Abrir la página?": "Open the page?",
    "¿Instalar la versión {v}? Tienes la {w}.": "Install version {v}? You have {w}.",
    "Actualización lista. ¿Reiniciar ahora?": "Update ready. Restart now?",
    "Las skins cargadas se cierran; tus archivos no cambian.": "Loaded skins will close; your files don't change.",
    "Cierra y abre el programa a mano.": "Close and open the app yourself.",
}
LANGUAGES = {"Español": "es", "English": "en"}
_language = "es"


def _compile(key: str):
    """Convierte «Hola {x}» en una expresión regular con el grupo «x»."""
    parts = re.split(r"\{(\w+)\}", key)
    regex = "".join(re.escape(part) if i % 2 == 0 else
                    rf"(?P<{part}>\d+)" if len(part) == 1 and part in "nmki" else f"(?P<{part}>.+)"
                    for i, part in enumerate(parts))
    return len("".join(parts[::2])), re.compile(regex), ENGLISH[key]


# Primero los moldes con más texto fijo, que son los más concretos.
_MOLDS = sorted((_compile(key) for key in ENGLISH if "{" in key), key=lambda m: -m[0])


def _english(text: str) -> str | None:
    if text in ENGLISH:
        return ENGLISH[text]
    for _size, regex, english in _MOLDS:
        match = regex.fullmatch(text)
        if match:
            return english.format(**{k: tr(v) if k.startswith("t_") else v
                                     for k, v in match.groupdict().items()})
    return None


def tr(text: str) -> str:
    """Traduce un texto de la interfaz; lo desconocido se queda igual."""
    if _language == "es" or not isinstance(text, str):
        return text
    found = _english(text)
    if found is not None:
        return found
    for separator in ("\n", " · "):  # por líneas y luego por trozos
        if separator in text:
            return separator.join(map(tr, text.split(separator)))
    return text


def set_language(code: str) -> None:
    global _language
    _language = code


class Translated:
    """Envuelve los diálogos de Tk para que sus textos salgan traducidos."""

    def __init__(self, module) -> None:
        self._module = module

    def __getattr__(self, name: str):
        function = getattr(self._module, name)

        def call(*args, **options):
            if "title" in options:
                options["title"] = tr(options["title"])
            if "filetypes" in options:
                options["filetypes"] = [(tr(label), kinds) for label, kinds in options["filetypes"]]
            return function(*map(tr, args), **options)
        return call


messagebox = Translated(tk_messagebox)
filedialog = Translated(tk_filedialog)


# ===========================================================================
# 1. Procesamiento de la imagen
# ===========================================================================

# Al pasar de 64x32 a 64x64 hay que crear el brazo y la pierna izquierdos: son
# copias en espejo de los derechos, cara por cara, como hace Minecraft.
# (x origen, y origen, ancho, alto, x destino, y destino)
LEGACY_LIMB_FACES = (
    # Pierna
    (4, 16, 4, 4, 20, 48),    # arriba
    (8, 16, 4, 4, 24, 48),    # abajo
    (0, 20, 4, 12, 24, 52),   # exterior
    (4, 20, 4, 12, 20, 52),   # frente
    (8, 20, 4, 12, 16, 52),   # interior
    (12, 20, 4, 12, 28, 52),  # atrás
    # Brazo
    (44, 16, 4, 4, 36, 48),
    (48, 16, 4, 4, 40, 48),
    (40, 20, 4, 12, 40, 52),
    (44, 20, 4, 12, 36, 52),
    (48, 20, 4, 12, 32, 52),
    (52, 20, 4, 12, 44, 52),
)


def load_png(source: str | os.PathLike | bytes) -> Image.Image:
    """Abre un PNG (ruta o contenido) y lo devuelve en RGBA de 32 bits."""
    try:
        with Image.open(io.BytesIO(source) if isinstance(source, bytes) else source,
                        formats=["PNG"]) as img:
            return img.convert("RGBA")
    except FileNotFoundError:
        raise SkinError("No se encontró el archivo.") from None
    except (OSError, SyntaxError, ValueError, Image.DecompressionBombError) as exc:
        raise SkinError(f"El archivo no es un PNG válido o está dañado.\n({exc})") from exc


def legacy_to_modern(img: Image.Image) -> Image.Image:
    """Convierte una skin clásica de 64x32 en una de 64x64."""
    out = Image.new("RGBA", (SKIN_SIZE, SKIN_SIZE), (0, 0, 0, 0))
    out.paste(img, (0, 0))

    # Muchas skins antiguas tienen la zona del sombrero rellena de un color
    # opaco. Sin limpiarla, la cabeza saldría dentro de un cubo sólido.
    hat = out.crop((32, 0, 64, 16))
    if hat.getchannel("A").getextrema()[0] >= 128:
        out.paste((0, 0, 0, 0), (32, 0, 64, 16))

    for sx, sy, w, h, dx, dy in LEGACY_LIMB_FACES:
        face = img.crop((sx, sy, sx + w, sy + h))
        out.paste(ImageOps.mirror(face), (dx, dy))
    return out


def normalize_skin(img: Image.Image) -> tuple[Image.Image, str]:
    """Devuelve (skin RGBA de 64x64 sin voltear, descripción de lo hecho)."""
    img = img.convert("RGBA")
    w, h = img.size
    notes = [f"{w}x{h}"]

    if w == h:
        target = (SKIN_SIZE, SKIN_SIZE)
    elif w == h * 2:
        target = (SKIN_SIZE, SKIN_SIZE // 2)
    else:
        raise SkinError(
            f"La imagen mide {w}x{h} y no tiene proporciones de skin.\n"
            "Usa 64x64, 64x32 o una versión HD como 128x128."
        )
    if w < SKIN_SIZE:
        raise SkinError(f"La imagen mide {w}x{h}; el ancho mínimo es de 64 píxeles.")

    if img.size != target:
        img = img.resize(target, Image.Resampling.NEAREST)
        notes.append(f"reducida a {target[0]}x{target[1]}")
        if w % SKIN_SIZE:
            notes.append("tamaño no múltiplo de 64, revisa el resultado")
    if target[1] == SKIN_SIZE // 2:
        img = legacy_to_modern(img)
        notes.append("clásica convertida a 64x64")

    # Los píxeles invisibles se guardan como 0,0,0,0, igual que en el juego.
    clean = Image.new("RGBA", img.size, (0, 0, 0, 0))
    visible = img.getchannel("A").point(lambda a: 255 if a else 0)
    clean.paste(img, (0, 0), visible)
    return clean, " · ".join(notes)


def looks_slim(skin: Image.Image) -> bool:
    """True si están vacías las zonas que solo se usan con brazos de 4px.

    Se miran la palma de la mano y el final de la cara trasera del brazo.
    Se toleran píxeles sueltos porque muchas skins traen restos ahí.
    """
    for box in ((50, 16, 52, 20), (54, 20, 56, 32)):
        alpha = skin.crop(box).getchannel("A").tobytes()
        if sum(a > 0 for a in alpha) * 4 < len(alpha):
            return True
    return False


# ===========================================================================
# 2. Codificación .3dst (Morton / PICA200)
# ===========================================================================

def morton_index(x: int, y: int) -> int:
    """Entrelaza los 3 bits de x e y: posición dentro de un bloque de 8x8."""
    return (
        (x & 1) | (y & 1) << 1
        | (x & 2) << 1 | (y & 2) << 2
        | (x & 4) << 2 | (y & 4) << 3
    )


def pixel_offset(x: int, y: int, width: int) -> int:
    """Posición en bytes de un píxel RGBA8 dentro de los datos swizzled."""
    tile = (y // 8) * (width // 8) + (x // 8)
    return (tile * 64 + morton_index(x & 7, y & 7)) * 4


def encode_3dst(img: Image.Image, flip: bool = True) -> bytes:
    """Genera un archivo .3dst completo en RGBA8 a partir de una imagen."""
    img = img.convert("RGBA")
    width, height = img.size
    for side in (width, height):
        if side < 8 or side & (side - 1):
            raise SkinError("El ancho y el alto deben ser potencias de 2 (mínimo 8).")
    if flip:
        img = ImageOps.flip(img)

    src = img.tobytes()
    dst = bytearray(width * height * 4)
    for y in range(height):
        for x in range(width):
            s = (y * width + x) * 4
            d = pixel_offset(x, y, width)
            dst[d:d + 4] = src[s:s + 4][::-1]  # RGBA -> ABGR

    header = HEADER.pack(
        MAGIC, MODE, FORMAT_RGBA8, width, height, width, height, MIP_LEVELS
    )
    return header + bytes(dst)


def decode_3dst(data: bytes, flip: bool = True) -> Image.Image:
    """Operación inversa a encode_3dst; sirve para verificar lo exportado."""
    if len(data) < HEADER.size:
        raise SkinError("El archivo .3dst está incompleto.")
    magic, mode, fmt, full_w, full_h, width, height, _mips = HEADER.unpack_from(data)
    if magic != MAGIC or mode != MODE or fmt != FORMAT_RGBA8:
        raise SkinError("No es un .3dst RGBA8 compatible.")
    if len(data) < HEADER.size + full_w * full_h * 4:
        raise SkinError("Faltan datos de píxeles en el .3dst.")

    out = bytearray(full_w * full_h * 4)
    for y in range(full_h):
        for x in range(full_w):
            s = HEADER.size + pixel_offset(x, y, full_w)
            d = (y * full_w + x) * 4
            out[d:d + 4] = data[s:s + 4][::-1]
    img = Image.frombytes("RGBA", (full_w, full_h), bytes(out))
    if flip:
        img = ImageOps.flip(img)
    return img.crop((0, 0, width, height))


# ===========================================================================
# 3. BJSON (JSON binario del juego)
# ===========================================================================
#
# Cinco secciones, cada una precedida por su longitud en uint32:
#   1. elementos (tipo, valor, extra) de 12 bytes, en orden de aparición
#   2. textos terminados en cero
#   3. índices de los elementos que pertenecen a listas
#   4. claves (hash, posición del nombre, índice del elemento), ordenadas por
#      hash dentro de cada objeto
#   5. nombres de las claves terminados en cero
# En listas y objetos, "extra" indica dónde empiezan sus hijos en 3 o en 4.

T_NULL, T_BOOL, T_INT, T_FLOAT, T_LIST, T_STR, T_DICT = range(7)


def joaat(text: str) -> int:
    """Hash Jenkins one-at-a-time sobre el texto en minúsculas."""
    h = 0
    for byte in text.lower().encode("utf-8"):
        h = (h + byte) & 0xFFFFFFFF
        h = (h + (h << 10)) & 0xFFFFFFFF
        h ^= h >> 6
    h = (h + (h << 3)) & 0xFFFFFFFF
    h ^= h >> 11
    return (h + (h << 15)) & 0xFFFFFFFF


def bjson_dumps(root: dict | list) -> bytes:
    items: list[bytes] = []
    texts, key_names = bytearray(), bytearray()
    list_index: list[int] = []
    keys: list[tuple[int, int, int]] = []

    def add(value) -> int:
        index = len(items)
        items.append(b"")
        if value is None:
            items[index] = struct.pack("<3I", T_NULL, 0, 0)
        elif isinstance(value, bool):
            items[index] = struct.pack("<3I", T_BOOL, value, 0)
        elif isinstance(value, int):
            items[index] = struct.pack("<IiI", T_INT, value, 0)
        elif isinstance(value, float):
            items[index] = struct.pack("<IfI", T_FLOAT, value, 0)
        elif isinstance(value, str):
            items[index] = struct.pack("<3I", T_STR, joaat(value), len(texts))
            texts.extend(value.encode("utf-8") + b"\0")
        elif isinstance(value, list):
            children = [add(child) for child in value]
            items[index] = struct.pack(
                "<3I", T_LIST, len(value), len(list_index) if value else 0)
            list_index.extend(children)
        elif isinstance(value, dict):
            own = []
            for key, child in value.items():
                position = len(key_names)
                key_names.extend(key.encode("utf-8") + b"\0")
                own.append((joaat(key), position, add(child)))
            items[index] = struct.pack(
                "<3I", T_DICT, len(value), len(keys) if value else 0)
            keys.extend(sorted(own, key=lambda k: k[0]))
        else:
            raise TypeError(f"Tipo no compatible con BJSON: {type(value).__name__}")
        return index

    add(root)
    u32 = struct.Struct("<I").pack
    return b"".join((
        u32(len(items)), *items,
        u32(len(texts)), bytes(texts),
        u32(len(list_index)), *(u32(i) for i in list_index),
        u32(len(keys)), *(struct.pack("<3I", *k) for k in keys),
        u32(len(key_names)), bytes(key_names),
    ))


def bjson_loads(data: bytes) -> dict | list:
    pos = 0

    def section(size: int) -> tuple[int, bytes]:
        nonlocal pos
        (count,) = struct.unpack_from("<I", data, pos)
        start, pos = pos + 4, pos + 4 + count * size
        if pos > len(data):
            raise ValueError("archivo incompleto")
        return count, data[start:pos]

    def text(blob: bytes, start: int) -> str:
        return blob[start:blob.index(b"\0", start)].decode("utf-8")

    try:
        total, items = section(12)
        _, texts = section(1)
        section(4)
        key_count, raw_keys = section(12)
        _, names = section(1)
        key_of = {}
        for i in range(key_count):
            _hash, name_pos, index = struct.unpack_from("<3I", raw_keys, i * 12)
            key_of[index] = text(names, name_pos)
        cursor = 0

        def read():
            nonlocal cursor
            if cursor >= total:
                raise ValueError("faltan elementos")
            kind, value, extra = struct.unpack_from("<3I", items, cursor * 12)
            at = cursor * 12 + 4
            cursor += 1
            if kind == T_NULL:
                return None
            if kind == T_BOOL:
                return bool(value)
            if kind == T_INT:
                return struct.unpack_from("<i", items, at)[0]
            if kind == T_FLOAT:
                return struct.unpack_from("<f", items, at)[0]
            if kind == T_STR:
                return text(texts, extra)
            if kind == T_LIST:
                return [read() for _ in range(value)]
            if kind == T_DICT:
                out = {}
                for _ in range(value):
                    key = key_of[cursor]
                    out[key] = read()
                return out
            raise ValueError(f"tipo desconocido {kind}")

        return read()
    except (struct.error, ValueError, KeyError, RecursionError) as exc:
        raise SkinError(f"El archivo BJSON está dañado o no es compatible ({exc}).") from exc


# ===========================================================================
# 4. Rutas y escritura en disco
# ===========================================================================

def clean_filename(name: str) -> str:
    """Valida un nombre personalizado y garantiza la extensión .3dst."""
    name = name.strip()
    if name.lower().endswith(".3dst"):
        name = name[:-5]
    name = name.rstrip(". ")
    if not name:
        raise SkinError("Escribe un nombre para el archivo personalizado.")
    if re.search(r'[<>:"/\\|?*\x00-\x1f]', name):
        raise SkinError('El nombre no puede contener ninguno de estos caracteres: < > : " / \\ | ? *')
    if re.fullmatch(r"(?i)(con|prn|aux|nul|com\d|lpt\d)", name):
        raise SkinError(f"«{name}» es un nombre reservado de Windows.")
    return name + ".3dst"


def new_skin_names(name: str) -> tuple[str, str]:
    """Devuelve (nombre visible, id de archivo), ambos en ASCII."""
    ascii_name = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode()
    file_id = re.sub(r"[^a-z0-9]+", "_", ascii_name.lower()).strip("_")
    if not file_id:
        raise SkinError("Escribe un nombre para la skin nueva (letras o números).")
    if len(file_id) > 40:
        raise SkinError("El nombre es demasiado largo (máximo 40 caracteres).")
    if file_id in RESERVED_IDS:
        raise SkinError(f"«{file_id}» ya lo usa el juego. Elige otro nombre.")
    clean_filename(file_id)  # descarta nombres reservados de Windows
    return " ".join(re.sub(r"[^\x20-\x7e]", " ", ascii_name).split()), file_id


def unique_skin_names(name: str, used: set[str]) -> tuple[str, str]:
    """Como new_skin_names, pero nunca falla: acorta, rellena y numera."""
    ascii_name = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode()
    base = re.sub(r"[^A-Za-z0-9]+", " ", ascii_name).strip()[:36].strip() or "Skin"
    candidate, number = base, 1
    while True:
        try:
            shown, file_id = new_skin_names(candidate)
            if file_id not in used:
                used.add(file_id)
                return shown, file_id
        except SkinError:
            pass  # nombre reservado: se prueba con un número
        number += 1
        candidate = f"{base} {number}"


def natural_key(text: str):
    """Orden natural: «2» va antes que «10»."""
    return [(0, int(t), "") if t.isdigit() else (1, 0, t)
            for t in re.findall(r"[0-9]+|[^0-9]+", text.lower())]


def is_hidden(parts) -> bool:
    return any(part.startswith((".", "__MACOSX")) for part in parts)


def find_pngs(folder: str | os.PathLike) -> list[Path]:
    """PNG de la carpeta y sus subcarpetas."""
    folder = Path(folder)
    return sorted(
        (p for p in folder.rglob("*")
         if p.suffix.lower() == ".png" and p.is_file()
         and not is_hidden(p.relative_to(folder).parts)),
        key=lambda p: natural_key(str(p.relative_to(folder))))


def read_zip(path: str | os.PathLike) -> list[tuple[Path, bytes]]:
    """Lee los PNG de un ZIP en memoria, sin extraer nada al disco."""
    max_file, max_total = 8 * 1024 * 1024, 256 * 1024 * 1024
    out, total = [], 0
    try:
        with zipfile.ZipFile(path) as archive:
            for info in sorted(archive.infolist(), key=lambda i: natural_key(i.filename)):
                name = Path(info.filename)
                if info.is_dir() or name.suffix.lower() != ".png" or is_hidden(name.parts):
                    continue
                total += info.file_size
                if info.file_size > max_file or total > max_total:
                    raise SkinError("El ZIP contiene imágenes demasiado grandes para ser skins.")
                out.append((name, archive.read(info)))
    except (OSError, zipfile.BadZipFile, RuntimeError, NotImplementedError) as exc:
        raise SkinError(f"No se pudo leer el ZIP. Puede estar dañado o tener contraseña.\n({exc})") from exc
    return out


def relative_path(region: str, filename: str, pack: str = PACK_REPLACE) -> Path:
    return Path("luma", "titles", REGIONS[region], *SKINPACKS_PATH, pack, filename)


def sd_destination(root: str | os.PathLike, region: str, filename: str,
                   pack: str = PACK_REPLACE) -> Path:
    """Ruta final. Si se eligió la carpeta "luma", se usa la que la contiene."""
    root = Path(root)
    if root.name.lower() == "luma":
        root = root.parent
    return root / relative_path(region, filename, pack)


def write_file(path: Path, data: bytes) -> None:
    """Crea las carpetas, escribe el archivo y comprueba lo que quedó en disco."""
    tmp = path.with_name(path.name + ".tmp")
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        try:
            with open(tmp, "wb") as fh:
                fh.write(data)
                fh.flush()
                os.fsync(fh.fileno())
            os.replace(tmp, path)
        finally:
            tmp.unlink(missing_ok=True)
        written = path.read_bytes()
    except OSError as exc:
        raise SkinError(
            f"No se pudo escribir en:\n{path}\n\n{exc.strerror or exc}\n\n"
            "Comprueba que haya espacio libre y que la SD no tenga activada "
            "la pestaña de bloqueo."
        ) from exc
    if written != data:
        raise SkinError("El archivo guardado no coincide con el generado. Revisa la tarjeta SD.")


def pack_names(name: str) -> tuple[str, str]:
    """Devuelve (título del paquete, nombre de su carpeta), ambos en ASCII."""
    ascii_name = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode()
    title = " ".join(re.sub(r"[^\x20-\x7e]", " ", ascii_name).split())
    folder = re.sub(r"[^A-Za-z0-9]+", "-", title).strip("-")
    if not folder:
        raise SkinError("Escribe un nombre para el paquete (letras o números).")
    if len(folder) > 40:
        raise SkinError("El nombre del paquete es demasiado largo (máximo 40 caracteres).")
    clean_filename(folder)
    return title, folder


def pack_folder(root: str | os.PathLike, folder: str) -> Path:
    root = Path(root)
    if root.name.lower() in ("luma", PACKS_DIR[0].lower()):
        root = root.parent
    return root.joinpath(*PACKS_DIR, folder)


def load_skindefs(path: Path) -> dict:
    """Lee la lista de la SD, o la original si aún no hay ninguna."""
    try:
        defs = bjson_loads(path.read_bytes())
    except FileNotFoundError:
        return default_skindefs()
    except OSError as exc:
        raise SkinError(f"No se pudo leer:\n{path}\n\n{exc.strerror or exc}") from exc
    if not (isinstance(defs, dict) and isinstance(defs.get("skins"), list)
            and all(isinstance(skin, dict) for skin in defs["skins"])):
        raise SkinError(f"No reconozco la estructura de:\n{path}\nNo se modificó nada.")
    return defs


class BaseList:
    """Lista de skins del paquete estándar: skindefs.bjson."""
    file = SKINDEFS

    def load(self, folder: Path) -> dict:
        return load_skindefs(folder / self.file)

    def dump(self, defs: dict) -> bytes:
        return bjson_dumps(defs)

    def entry(self, name: str, file_id: str, model: str) -> dict:
        return skin_entry(name, file_id, model)

    def file_id(self, skin: dict) -> str | None:
        """Id de archivo de una skin añadida, o None si es del juego."""
        match = re.fullmatch(rf"skinpacks/{PACK_ADD}/([A-Za-z0-9_-]+)",
                             str(skin.get("id", "")), re.I)
        if match and match[1].lower() not in RESERVED_IDS:
            return match[1]
        return None

    def title(self, skin: dict) -> str:
        return str(skin.get("name", ""))


class PackList(BaseList):
    """Lista de un paquete propio del mod 1.10: skins.json."""
    file = PACK_LIST

    def __init__(self, title: str, folder_name: str) -> None:
        self.pack_title, self.folder_name = title, folder_name

    def load(self, folder: Path) -> dict:
        path = folder / self.file
        try:
            defs = json.loads(path.read_text("utf-8-sig"))
        except FileNotFoundError:
            defs = {"serialize_name": self.folder_name, "localization_name": self.pack_title,
                    "skins": []}
        except (OSError, ValueError) as exc:
            raise SkinError(f"No se pudo leer:\n{path}\n\n{exc}\nNo se modificó nada.") from exc
        if not (isinstance(defs, dict) and isinstance(defs.get("skins"), list)
                and all(isinstance(skin, dict) for skin in defs["skins"])):
            raise SkinError(f"No reconozco la estructura de:\n{path}\nNo se modificó nada.")
        return defs

    def dump(self, defs: dict) -> bytes:
        return (json.dumps(defs, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

    def entry(self, name: str, file_id: str, model: str) -> dict:
        return {"localization_name": name, "geometry": GEOMETRY[model],
                "texture": f"{file_id}.3dst", "type": "free"}

    def file_id(self, skin: dict) -> str | None:
        match = re.fullmatch(r"([A-Za-z0-9 _-]+)\.3dst", str(skin.get("texture", "")), re.I)
        return match[1] if match else None

    def title(self, skin: dict) -> str:
        return str(skin.get("localization_name", ""))


BASE_LIST = BaseList()


def register_skin(defs: dict, name: str, file_id: str, model: str,
                  kind: BaseList = BASE_LIST) -> bool:
    """Añade la skin al final de la lista. Devuelve False si ya estaba y se actualizó."""
    entry = kind.entry(name, file_id, model)
    for i, skin in enumerate(defs["skins"]):
        if (kind.file_id(skin) or "").lower() == file_id.lower():
            defs["skins"][i] = entry
            return False
    defs["skins"].append(entry)
    return True


def add_skins(folder: Path, textures: list[tuple[str, bytes]], defs: dict,
              progress=lambda done, total: None, kind: BaseList = BASE_LIST) -> None:
    """Guarda las texturas y al final la lista, para no registrar algo inexistente."""
    listing = folder / kind.file
    encoded = kind.dump(defs)
    for i, (filename, data) in enumerate(textures, 1):
        write_file(folder / filename, data)
        progress(i, len(textures))
    backup = folder / (kind.file + ".bak")
    if listing.exists() and not backup.exists():
        write_file(backup, listing.read_bytes())
    write_file(listing, encoded)


def list_added(folder: Path, kind: BaseList = BASE_LIST) -> list[tuple[str, str, bool]]:
    """Skins añadidas en la SD: (id, nombre, brazos delgados)."""
    return [(file_id, kind.title(skin) or file_id, skin.get("geometry") == GEOMETRY[MODEL_ALEX])
            for skin in kind.load(folder)["skins"]
            if (file_id := kind.file_id(skin))]


def remove_skins(folder: Path, file_ids: list[str], kind: BaseList = BASE_LIST) -> None:
    """Quita skins añadidas: primero de la lista y después sus texturas."""
    defs = kind.load(folder)
    doomed = {kind.file_id(skin) for skin in defs["skins"]} & set(file_ids) - {None}
    defs["skins"] = [skin for skin in defs["skins"] if kind.file_id(skin) not in doomed]
    try:
        if isinstance(kind, PackList) and not defs["skins"]:
            (folder / kind.file).unlink(missing_ok=True)  # un paquete vacío no debe quedar
        else:
            write_file(folder / kind.file, kind.dump(defs))
        for file_id in doomed:
            (folder / f"{file_id}.3dst").unlink(missing_ok=True)
    except OSError as exc:
        raise SkinError(f"No se pudo borrar: {exc.strerror or exc}") from exc


def read_3dst(path: str | os.PathLike) -> Image.Image:
    try:
        return decode_3dst(Path(path).read_bytes())
    except OSError as exc:
        raise SkinError(f"No se pudo leer {Path(path).name}: {exc.strerror or exc}") from exc


def save_png(img: Image.Image, path: Path) -> None:
    buffer = io.BytesIO()
    img.save(buffer, "PNG")
    write_file(path, buffer.getvalue())


def free_path(path: Path) -> Path:
    """Evita sobrescribir: nombre.png, nombre_2.png, nombre_3.png…"""
    candidate, number = path, 1
    while candidate.exists():
        number += 1
        candidate = path.with_name(f"{path.stem}_{number}{path.suffix}")
    return candidate


def mount_points() -> list[Path]:
    """Carpetas donde el sistema monta las unidades extraíbles."""
    if sys.platform == "win32":
        return [Path(f"{letter}:/") for letter in "DEFGHIJKLMNOPQRSTUVWXYZ"]
    parents = ["/Volumes"] if sys.platform == "darwin" else ["/media", "/run/media", "/mnt"]
    found = []
    for parent in map(Path, parents):
        for pattern in ("*", "*/*"):
            try:
                found += parent.glob(pattern)
            except OSError:
                pass
    return found


def find_sd_cards() -> list[Path]:
    """Unidades que parecen la SD de una 3DS."""
    cards = []
    for root in mount_points():
        try:
            if (root / "Nintendo 3DS").is_dir() or (
                    (root / "luma").is_dir() and (root / "boot.firm").is_file()):
                cards.append(root)
        except OSError:
            pass  # unidad sin tarjeta o sin permiso
    return cards


def load_logo() -> Image.Image:
    return Image.open(io.BytesIO(base64.b64decode(LOGO_PNG))).convert("RGBA")


def tiled(png: str, width: int, height: int, zoom: int = 3, light: float = 0.6) -> Image.Image:
    """Mosaico de un bloque, oscurecido para que lo de encima se lea bien."""
    tile = Image.open(io.BytesIO(base64.b64decode(png))).convert("RGB")
    tile = tile.point(lambda v: int(v * light)).resize(
        (tile.width * zoom, tile.height * zoom), Image.Resampling.NEAREST)
    out = Image.new("RGB", (width, height))
    for y in range(0, height, tile.height):
        for x in range(0, width, tile.width):
            out.paste(tile, (x, y))
    return out


def make_icon(size: int = 256) -> Image.Image:
    """El logo centrado en un cuadrado transparente."""
    logo = ImageOps.contain(load_logo(), (size, size), Image.Resampling.LANCZOS)
    icon = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    icon.alpha_composite(logo, ((size - logo.width) // 2, (size - logo.height) // 2))
    return icon


# ---------------------------------------------------------------------------
# Actualizaciones
# ---------------------------------------------------------------------------
#
# El programa descargado trae su propio Python, que casi nunca cambia. Una
# actualización es solo este archivo .py: se guarda en la carpeta del usuario y,
# al abrir, se usa en lugar del incluido. Si falla al arrancar, se descarta.

def data_folder() -> Path:
    if sys.platform == "win32":
        base = Path(os.environ.get("LOCALAPPDATA") or Path.home())
    elif sys.platform == "darwin":
        base = Path.home() / "Library" / "Application Support"
    else:
        base = Path(os.environ.get("XDG_DATA_HOME") or Path.home() / ".local/share")
    return base / "skin-converter-3ds"


def load_language() -> str:
    """Idioma guardado o, la primera vez, el del sistema."""
    try:
        code = json.loads((data_folder() / "settings.json").read_text("utf-8"))["language"]
        if code in LANGUAGES.values():
            return code
    except (OSError, ValueError, KeyError, TypeError):
        pass
    try:
        system = locale.getlocale()[0] or ""
    except ValueError:
        system = ""
    system = system or os.environ.get("LC_ALL") or os.environ.get("LANG") or ""
    return "es" if system.lower().startswith(("es", "spanish")) else "en"


def save_language(code: str) -> None:
    try:
        write_file(data_folder() / "settings.json", json.dumps({"language": code}).encode("utf-8"))
    except SkinError:
        pass  # solo se pierde la preferencia


def version_key(text: str) -> tuple[int, ...]:
    if not re.fullmatch(r"\d{1,4}(\.\d{1,4}){1,3}", str(text)):
        raise SkinError("La actualización tiene un número de versión no válido.")
    return tuple(map(int, text.split(".")))


def download(url: str, limit: int) -> bytes:
    """Descarga por HTTPS, con un tamaño máximo."""
    try:
        import certifi
        context = ssl.create_default_context(cafile=certifi.where())
    except (ImportError, OSError):
        context = ssl.create_default_context()
    request = urllib.request.Request(url, headers={"User-Agent": f"SkinConverter3DS/{APP_VERSION}"})
    try:
        with urllib.request.urlopen(request, timeout=15, context=context) as answer:
            if not answer.geturl().startswith("https://"):
                raise SkinError("La descarga no es segura (no usa HTTPS).")
            data = answer.read(limit + 1)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            raise SkinError("Todavía no hay actualizaciones publicadas.") from exc
        raise SkinError(f"El servidor respondió con el error {exc.code}.") from exc
    except (OSError, ValueError) as exc:
        raise SkinError("No se pudo conectar. Revisa tu internet.") from exc
    if len(data) > limit:
        raise SkinError("La descarga es más grande de lo esperado.")
    return data


def find_update() -> dict | None:
    """Datos de la versión publicada, o None si ya tienes la última."""
    try:
        info = json.loads(download(UPDATE_URL + UPDATE_LIST, 64 * 1024).decode("utf-8"))
        info = {"version": str(info["version"]), "sha256": str(info["sha256"]).lower(),
                "runtime": int(info["runtime"]), "notes": str(info.get("notes", ""))[:600]}
    except (ValueError, KeyError, TypeError) as exc:
        raise SkinError("Los datos de la actualización no son válidos.") from exc
    return info if version_key(info["version"]) > version_key(APP_VERSION) else None


def source_version(code: bytes) -> str:
    match = re.search(rb'^APP_VERSION = "([\d.]+)"', code, re.M)
    return match[1].decode() if match else ""


def install_update(info: dict) -> None:
    """Descarga el código nuevo, lo comprueba y lo deja listo para el próximo inicio."""
    code = download(UPDATE_URL + UPDATE_CODE, 8 * 1024 * 1024)
    if hashlib.sha256(code).hexdigest() != info["sha256"]:
        raise SkinError("La descarga llegó dañada o incompleta. No se instaló nada.")
    if source_version(code) != info["version"]:
        raise SkinError("La versión descargada no es la anunciada. No se instaló nada.")
    try:
        compile(code, UPDATE_CODE, "exec")
    except (SyntaxError, ValueError) as exc:
        raise SkinError("La actualización tiene un error. No se instaló nada.") from exc
    folder = data_folder()
    write_file(folder / UPDATE_CODE, code)
    write_state({"version": info["version"], "sha256": info["sha256"], "starting": False})


def write_state(state: dict) -> None:
    write_file(data_folder() / "installed.json", json.dumps(state).encode("utf-8"))


def read_state() -> dict:
    try:
        state = json.loads((data_folder() / "installed.json").read_text("utf-8"))
        return state if isinstance(state, dict) else {}
    except (OSError, ValueError):
        return {}


def run_installed_update() -> bool:
    """Ejecuta la actualización guardada. Devuelve False si no hay o si falló."""
    state = read_state()
    try:
        if not state or version_key(state["version"]) <= version_key(APP_VERSION):
            return False
        path = data_folder() / UPDATE_CODE
        if state.get("starting") or hashlib.sha256(path.read_bytes()).hexdigest() != state["sha256"]:
            raise SkinError("no arrancó bien la vez anterior o está dañada")
        write_state({**state, "starting": True})  # confirm_start lo quita si todo va bien
        os.environ.setdefault("SKIN_CONVERTER_SOURCE", os.path.abspath(__file__))
        runpy.run_path(str(path), run_name="__main__")
        return True
    except Exception as exc:  # cualquier fallo: volver a la versión incluida
        print(f"Actualización descartada: {exc}", file=sys.stderr)
        try:
            write_state({})
        except SkinError:
            pass
        return False


def confirm_start() -> None:
    state = read_state()
    if state.get("starting"):
        try:
            write_state({**state, "starting": False})
        except SkinError:
            pass


def program_command() -> list[str]:
    """Cómo volver a abrir el programa tal como lo abrió el usuario."""
    # En un AppImage, sys.executable apunta a una carpeta temporal.
    if os.environ.get("APPIMAGE"):
        return [os.environ["APPIMAGE"]]
    if getattr(sys, "frozen", False):
        return [sys.executable]
    return [sys.executable, os.environ.get("SKIN_CONVERTER_SOURCE") or os.path.abspath(__file__)]


def make_update(notes: str) -> Path:
    """Crea el update.json de este archivo, para publicarlo junto a él."""
    code = Path(__file__).read_bytes()
    path = Path(__file__).resolve().with_name(UPDATE_LIST)
    write_file(path, (json.dumps({
        "version": APP_VERSION, "runtime": RUNTIME, "sha256": hashlib.sha256(code).hexdigest(),
        "notes": notes}, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    return path


def can_create_launcher() -> bool:
    return sys.platform.startswith("linux")


def create_launcher() -> Path:
    """Crea el acceso directo en el menú de aplicaciones de Linux."""
    command = program_command()

    def quote(arg: str) -> str:
        arg = re.sub(r'(["`$\\\\])', r"\\\1", arg).replace("%", "%%")
        return f'"{arg}"'

    base = Path(os.environ.get("XDG_DATA_HOME") or Path.home() / ".local/share")
    path = base / "applications" / "skin-converter-3ds.desktop"
    icon = base / "icons" / "skin-converter-3ds.png"
    save_png(make_icon(), icon)
    text = "\n".join((
        "[Desktop Entry]", "Type=Application", f"Name={APP_NAME}",
        "Comment=Convert and draw Minecraft skins for New Nintendo 3DS",
        "Comment[es]=Convierte y dibuja skins de Minecraft para New Nintendo 3DS",
        "Exec=" + " ".join(map(quote, command)),
        f"Icon={icon}", "Terminal=false", "Categories=Utility;", ""))
    write_file(path, text.encode("utf-8"))
    path.with_name("mc3ds-skin-converter.desktop").unlink(missing_ok=True)  # nombre anterior
    return path


# ===========================================================================
# 5. Vista previa
# ===========================================================================

def checkerboard(width: int, height: int, cell: int = 8) -> Image.Image:
    """Fondo de cuadros para que se note la transparencia."""
    small = Image.new("RGBA", (width // cell + 1, height // cell + 1))
    small.putdata([
        (58, 62, 70, 255) if (x + y) % 2 else (46, 50, 57, 255)
        for y in range(small.height) for x in range(small.width)
    ])
    return small.resize((small.width * cell, small.height * cell),
                        Image.Resampling.NEAREST).crop((0, 0, width, height))


def render_front(skin: Image.Image, slim: bool) -> Image.Image:
    """Dibujo plano de frente (16x32 píxeles), para las miniaturas."""
    arm = 3 if slim else 4
    out = Image.new("RGBA", (16, 32), (0, 0, 0, 0))
    for base, overlay, size, pos in (
        ((8, 8), (40, 8), (8, 8), (4, 0)),
        ((20, 20), (20, 36), (8, 12), (4, 8)),
        ((44, 20), (44, 36), (arm, 12), (4 - arm, 8)),
        ((36, 52), (52, 52), (arm, 12), (12, 8)),
        ((4, 20), (4, 36), (4, 12), (4, 20)),
        ((20, 52), (4, 52), (4, 12), (8, 20)),
    ):
        for x, y in (base, overlay):
            out.alpha_composite(skin.crop((x, y, x + size[0], y + size[1])), pos)
    return out


def body_boxes(slim: bool):
    """Cajas del personaje: (x, y, z, ancho, alto, fondo, u, v, inflado).

    X crece hacia la derecha de la pantalla, Y hacia abajo y Z hacia quien mira.
    """
    arm = 3 if slim else 4
    for x, y, z, w, h, d, base, overlay, grow in (
        (-4, -16, -4, 8, 8, 8, (0, 0), (32, 0), 0.5),               # cabeza
        (-4, -8, -2, 8, 12, 4, (16, 16), (16, 32), 0.25),           # torso
        (-4 - arm, -8, -2, arm, 12, 4, (40, 16), (40, 32), 0.25),   # brazo derecho
        (4, -8, -2, arm, 12, 4, (32, 48), (48, 48), 0.25),          # brazo izquierdo
        (-4, 4, -2, 4, 12, 4, (0, 16), (0, 32), 0.25),              # pierna derecha
        (0, 4, -2, 4, 12, 4, (16, 48), (0, 48), 0.25),              # pierna izquierda
    ):
        yield x, y, z, w, h, d, *base, 0.0
        yield x, y, z, w, h, d, *overlay, grow


def model_quads(skin: Image.Image, slim: bool, yaw: float, pitch: float,
                outer: bool = True) -> list:
    """Polígonos visibles del personaje girado, del más lejano al más cercano.

    Cada uno es (profundidad, 4 puntos, color, píxel de la skin).
    """
    cy, sy = math.cos(yaw), math.sin(yaw)
    cp, sp = math.cos(pitch), math.sin(pitch)

    def rotate(x, y, z):
        x, z = x * cy + z * sy, z * cy - x * sy
        return x, y * cp + z * sp, z * cp - y * sp

    pixels = skin.load()
    quads = []
    for x, y, z, w, h, d, u, v, g in body_boxes(slim):
        if g and not outer:
            continue
        x0, y0, z0 = x - g, y - g, z - g
        x1, y1, z1 = x + w + g, y + h + g, z + d + g
        dx, dy, dz = x1 - x0, y1 - y0, z1 - z0
        # (normal, esquina, eje u, eje v, columnas, filas, u, v, brillo)
        for normal, corner, au, av, cols, rows, tu, tv, light in (
            ((0, 0, 1), (x0, y0, z1), (dx, 0, 0), (0, dy, 0), w, h, u + d, v + d, 1.0),
            ((0, 0, -1), (x1, y0, z0), (-dx, 0, 0), (0, dy, 0), w, h, u + 2 * d + w, v + d, 1.0),
            ((-1, 0, 0), (x0, y0, z0), (0, 0, dz), (0, dy, 0), d, h, u, v + d, 0.82),
            ((1, 0, 0), (x1, y0, z1), (0, 0, -dz), (0, dy, 0), d, h, u + d + w, v + d, 0.82),
            ((0, -1, 0), (x0, y0, z0), (dx, 0, 0), (0, 0, dz), w, d, u + d, v, 1.0),
            ((0, 1, 0), (x0, y1, z0), (dx, 0, 0), (0, 0, dz), w, d, u + d + w, v, 0.65),
        ):
            if rotate(*normal)[2] <= 0:
                continue  # la cara mira hacia el otro lado
            ox, oy, oz = rotate(*corner)
            ux, uy, uz = (c / cols for c in rotate(*au))
            vx, vy, vz = (c / rows for c in rotate(*av))
            for j in range(rows):
                for i in range(cols):
                    r, gr, b, a = pixels[tu + i, tv + j]
                    if not a:
                        continue
                    px, py = ox + i * ux + j * vx, oy + i * uy + j * vy
                    depth = oz + (i + 0.5) * uz + (j + 0.5) * vz
                    quads.append((depth, (
                        px, py, px + ux, py + uy,
                        px + ux + vx, py + uy + vy, px + vx, py + vy,
                    ), (int(r * light), int(gr * light), int(b * light), 255),
                        (tu + i, tv + j)))

    quads.sort(key=lambda q: q[0])
    return quads


def draw_quads(quads: list, size: tuple[int, int], scale: float) -> Image.Image:
    out = Image.new("RGBA", size, (0, 0, 0, 0))
    draw = ImageDraw.Draw(out)
    mx, my = size[0] / 2, size[1] / 2
    for _, p, color, _pixel in quads:
        draw.polygon([(p[k] * scale + mx, p[k + 1] * scale + my) for k in range(0, 8, 2)],
                     fill=color)
    return out


def render_3d(skin: Image.Image, slim: bool, yaw: float, pitch: float,
              size: tuple[int, int], scale: float) -> Image.Image:
    """Dibuja el personaje girado; cada píxel de la skin es un polígono."""
    return draw_quads(model_quads(skin, slim, yaw, pitch), size, scale)


def pick_quad(quads: list, x: float, y: float) -> tuple[int, int] | None:
    """Píxel de la skin que se ve en el punto (x, y) del modelo."""
    for _, p, _color, pixel in reversed(quads):
        sides = [(p[k2] - p[k]) * (y - p[k + 1]) - (p[k2 + 1] - p[k + 1]) * (x - p[k])
                 for k, k2 in ((0, 2), (2, 4), (4, 6), (6, 0))]
        if min(sides) >= 0 or max(sides) <= 0:
            return pixel
    return None


def skin_faces(slim: bool) -> list[tuple[str, bool, tuple[int, int, int, int]]]:
    """Zonas de la skin que usa el juego: (nombre, capa exterior, rectángulo)."""
    names = ("Cabeza", "Torso", "Brazo derecho", "Brazo izquierdo",
             "Pierna derecha", "Pierna izquierda")
    faces = []
    for i, (_x, _y, _z, w, h, d, u, v, grow) in enumerate(body_boxes(slim)):
        for side, x, y, fw, fh in (
            ("frente", u + d, v + d, w, h), ("atrás", u + 2 * d + w, v + d, w, h),
            ("lado derecho", u, v + d, d, h), ("lado izquierdo", u + d + w, v + d, d, h),
            ("arriba", u + d, v, w, d), ("abajo", u + d + w, v, w, d),
        ):
            faces.append((f"{names[i // 2]}, {side}", bool(grow), (x, y, x + fw, y + fh)))
    return faces


def blank_skin(slim: bool) -> Image.Image:
    """Maniquí liso para empezar a dibujar; la capa exterior queda vacía."""
    colors = {"Cabeza": 205, "Torso": 175, "Brazo": 190, "Pierna": 160}
    out = Image.new("RGBA", (SKIN_SIZE, SKIN_SIZE), (0, 0, 0, 0))
    for name, outer, box in skin_faces(slim):
        if not outer:
            gray = colors[name.split(",")[0].split()[0]]
            out.paste((gray, gray, gray, 255), box)
    return out


def connected_pixels(skin: Image.Image, start: tuple[int, int],
                     box: tuple[int, int, int, int]) -> list[tuple[int, int]]:
    """Píxeles del mismo color que tocan a «start», sin salir de su cara."""
    pixels = skin.load()
    old = pixels[start]
    pending, found = [start], set()
    while pending:
        x, y = pending.pop()
        if (box[0] <= x < box[2] and box[1] <= y < box[3]
                and (x, y) not in found and pixels[x, y] == old):
            found.add((x, y))
            pending += ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))
    return list(found)


TEXTURES = ("Liso", "Ruido", "Tela", "Rayas", "Cuadros", "Degradado")


def texture_light(texture: str, x: int, y: int, box: tuple[int, int, int, int]) -> float:
    """Cuánto aclara (más de 1) u oscurece una textura ese píxel."""
    if texture == "Ruido":
        return 0.84 + (((x * 73856093) ^ (y * 19349663)) * 2654435761 >> 7) % 100 / 100 * 0.32
    if texture == "Tela":
        return 1.08 if (x + y) % 2 else 0.9
    if texture == "Rayas":
        return 1.05 if (x - box[0]) // 2 % 2 == 0 else 0.76
    if texture == "Cuadros":
        return 1.08 if ((x - box[0]) // 2 + (y - box[1]) // 2) % 2 else 0.78
    if texture == "Degradado":
        return 1.2 - 0.5 * (y - box[1]) / max(1, box[3] - box[1] - 1)
    return 1.0


def mirror_map(slim: bool) -> dict[tuple[int, int], tuple[int, int]]:
    """A qué píxel corresponde cada uno al reflejar el personaje."""
    boxes = {(name, outer): box for name, outer, box in skin_faces(slim)}
    swap = {"derecho": "izquierdo", "izquierdo": "derecho",
            "derecha": "izquierda", "izquierda": "derecha"}
    out = {}
    for (name, outer), (x0, y0, x1, y1) in boxes.items():
        other = re.sub(r"\b(derech|izquierd)[oa]\b", lambda m: swap[m[0]], name)
        tx0, ty0, tx1, _ = boxes[other, outer]
        for y in range(y0, y1):
            for x in range(x0, x1):
                out[x, y] = (tx1 - 1 - (x - x0), ty0 + y - y0)
    return out


def line_points(a: tuple[int, int], b: tuple[int, int]) -> list[tuple[int, int]]:
    steps = max(abs(b[0] - a[0]), abs(b[1] - a[1]), 1)
    return [(round(a[0] + (b[0] - a[0]) * i / steps), round(a[1] + (b[1] - a[1]) * i / steps))
            for i in range(steps + 1)]


# ===========================================================================
# 6. Interfaz gráfica
# ===========================================================================

@dataclass
class Item:
    """Una skin cargada desde una carpeta o un ZIP."""
    path: Path
    raw: Image.Image
    skin: Image.Image
    notes: str
    name: str
    model: str
    chosen: bool = True


FONT_FAMILY = "Monocraft"
FONT_SIZE = 18  # a este tamaño cada píxel de la letra ocupa 2x2 exactos


def load_font_mac(path: Path) -> None:
    """Registra la fuente en macOS solo para este proceso."""
    base = "/System/Library/Frameworks/{0}.framework/{0}"
    cf = ctypes.CDLL(base.format("CoreFoundation"))
    ct = ctypes.CDLL(base.format("CoreText"))
    make_url = cf.CFURLCreateFromFileSystemRepresentation
    make_url.restype = ctypes.c_void_p
    make_url.argtypes = (ctypes.c_void_p, ctypes.c_char_p, ctypes.c_long, ctypes.c_bool)
    register = ct.CTFontManagerRegisterFontsForURL
    register.restype = ctypes.c_bool
    register.argtypes = (ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p)
    cf.CFRelease.restype, cf.CFRelease.argtypes = None, (ctypes.c_void_p,)
    raw = os.fsencode(path)
    url = make_url(None, raw, len(raw), False)
    if url:
        register(url, 1, None)  # 1 = solo este proceso
        cf.CFRelease(url)


def setup_font() -> None:
    """Deja Monocraft disponible solo para este programa, sin instalarla."""
    if sys.platform == "win32":
        base = Path(os.environ.get("LOCALAPPDATA") or Path.home())
    else:
        base = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    folder = base / "skin-converter-3ds"
    font = folder / "Monocraft.ttf"
    try:
        write_file(font, base64.b64decode(FONT_TTF))
        if sys.platform.startswith("linux"):
            config = folder / "fonts.conf"
            system = os.environ.get("FONTCONFIG_FILE") or "/etc/fonts/fonts.conf"
            if system == str(config):
                system = "/etc/fonts/fonts.conf"
            write_file(config, f"""<?xml version="1.0"?>
<!DOCTYPE fontconfig SYSTEM "fonts.dtd">
<fontconfig>
  <include ignore_missing="yes">{escape(system)}</include>
  <dir>{escape(str(folder))}</dir>
  <match target="font">
    <test name="family"><string>{FONT_FAMILY}</string></test>
    <edit name="antialias" mode="assign"><bool>false</bool></edit>
    <edit name="hinting" mode="assign"><bool>false</bool></edit>
  </match>
</fontconfig>
""".encode("utf-8"))
            os.environ["FONTCONFIG_FILE"] = str(config)  # Tk lo lee al arrancar
        elif sys.platform == "darwin":
            load_font_mac(font)
        else:
            ctk.FontManager.load_font(str(font))
    except (SkinError, OSError, AttributeError):
        pass  # sin la fuente, el programa funciona con la del sistema


def ui_font() -> tuple[str, int]:
    return FONT_FAMILY, -FONT_SIZE


class StoneBox(tk.Canvas):
    """Contenedor con fondo de piedra, alineado con el resto de la ventana."""
    COLOR = "#3b3b3b"  # tono medio de la piedra oscurecida
    TILE = 16 * 3
    LIGHT = 0.42
    _sheet: Image.Image | None = None

    def __init__(self, parent, columns: int = 0, **options) -> None:
        super().__init__(parent, highlightthickness=0, bd=0, bg=self.COLOR, **options)
        if columns:
            self.grid_columnconfigure(tuple(range(columns)), weight=1, uniform="c")
        self._stone: ImageTk.PhotoImage | None = None
        self._last: tuple[int, ...] = ()
        self.bind("<Configure>", lambda _e: self.after_idle(self.paint))

    def paint(self, force: bool = False) -> None:
        if not self.winfo_exists():
            return
        width, height = self.winfo_width(), self.winfo_height()
        top = self.winfo_toplevel()
        x = (self.winfo_rootx() - top.winfo_rootx()) % self.TILE
        y = (self.winfo_rooty() - top.winfo_rooty()) % self.TILE
        place = (width, height, x, y)
        if (place == self._last and not force) or width < 2 or height < 2:
            return
        self._last = place
        sheet = StoneBox._sheet
        if sheet is None or sheet.width < x + width or sheet.height < y + height:
            sheet = StoneBox._sheet = tiled(
                STONE_PNG, max(1000, x + width), max(800, y + height), light=self.LIGHT)
        self._stone = ImageTk.PhotoImage(sheet.crop((x, y, x + width, y + height)), master=self)
        self.delete("stone")
        self.create_image(0, 0, anchor="nw", image=self._stone, tags="stone")
        self.tag_lower("stone")


class StoneLabel(StoneBox):
    """Texto con sombra directamente sobre la piedra."""

    def __init__(self, parent, text: str = "", text_color: str = "#ffffff",
                 wrap: bool = True) -> None:
        super().__init__(parent, height=20, width=10)
        self._text, self._color, self._wrap = text, text_color, wrap
        self.write()

    def cget(self, key: str):
        return self._text if key == "text" else super().cget(key)

    def configure(self, **options) -> None:
        if not {"text", "text_color"} & options.keys():
            super().configure(**options)
            return
        self._text = options.get("text", self._text)
        self._color = options.get("text_color", self._color)
        self.write()

    def paint(self, force: bool = False) -> None:
        if self.winfo_exists():
            self.write()
            super().paint(force)

    def write(self) -> None:
        self.delete("text")
        width = max(0, self.winfo_width() - 4) if self._wrap and self.winfo_width() > 20 else 0
        for offset, color in ((2, "#151515"), (0, self._color)):
            item = self.create_text(offset, offset, anchor="nw", text=tr(self._text), fill=color,
                                    font=ui_font(), width=width, tags="text")
        box = self.bbox(item) or (0, 0, 0, 0)
        height = max(20, box[3] + 2)
        if int(float(super().cget("height"))) != height:
            super().configure(height=height)
        if not self._wrap:
            super().configure(width=box[2] + 4)


class BlockButton(tk.Canvas):
    """Botón con relieve de píxeles, como los del menú de Minecraft."""
    #          cara       luz        sombra
    STYLES = {
        "gray": ("#6f6f6f", "#a9a9a9", "#4a4a4a"),
        "green": ("#3d8b37", "#6cc164", "#255a21"),
        "red": ("#a33a3a", "#d87070", "#692222"),
        "black": ("#000000", "#a0a0a0", "#a0a0a0"),
    }
    OFF = ("#3a3a3a", "#4e4e4e", "#2a2a2a")

    def __init__(self, parent, text: str = "", command=None, style: str = "gray",
                 height: int = 34, width: int | None = None) -> None:
        self._text, self._command, self._style = text, command, style
        self._state, self._over, self._down, self._focus = "normal", False, False, False
        self._fixed = width is not None
        super().__init__(parent, height=height, width=width or self._needed(),
                         highlightthickness=0, bd=0, bg="#000000", cursor="hand2", takefocus=1)
        self.bind("<Configure>", lambda _e: self.draw())
        self.bind("<Enter>", lambda _e: self._set(over=True))
        self.bind("<Leave>", lambda _e: self._set(over=False, down=False))
        self.bind("<ButtonPress-1>", lambda _e: self._set(down=True))
        self.bind("<ButtonRelease-1>", self._release)
        self.bind("<FocusIn>", lambda _e: self._set(focus=True))
        self.bind("<FocusOut>", lambda _e: self._set(focus=False))
        for key in ("<space>", "<Return>"):
            self.bind(key, lambda _e: self.invoke())

    def _needed(self) -> int:
        return len(tr(self._text)) * FONT_SIZE * 2 // 3 + 20

    def _set(self, over: bool | None = None, down: bool | None = None,
             focus: bool | None = None) -> None:
        self._over = self._over if over is None else over
        self._down = self._down if down is None else down
        self._focus = self._focus if focus is None else focus
        self.draw()

    def _release(self, _event) -> None:
        fire = self._down and self._over
        self._set(down=False)
        if fire:
            self.invoke()

    def invoke(self) -> None:
        if self._state == "normal" and self._command is not None:
            self._command()

    def cget(self, key: str):
        own = {"text": self._text, "state": self._state, "style": self._style}
        return own[key] if key in own else super().cget(key)

    def configure(self, **options) -> None:
        changed = {"text", "state", "style"} & options.keys()
        self._text = options.pop("text", self._text)
        self._state = options.pop("state", self._state)
        self._style = options.pop("style", self._style)
        if changed:
            super().configure(cursor="hand2" if self._state == "normal" else "arrow")
            if "text" in changed and not self._fixed:
                super().configure(width=self._needed())
            self.draw()
        if options:
            super().configure(**options)

    def retranslate(self) -> None:
        if not self._fixed:
            super().configure(width=self._needed())
        self.draw()

    def draw(self) -> None:
        w, h = self.winfo_width(), self.winfo_height()
        self.delete("all")
        if w < 8:
            return
        text = tr(self._text)
        on = self._state == "normal"
        face, light, dark = self.STYLES[self._style] if on else self.OFF
        press = on and self._down
        if press:
            light, dark = dark, light
        active = on and (self._over or self._focus)
        self.create_rectangle(0, 0, w, h, fill="#ffffff" if active else "#000000", width=0)
        self.create_rectangle(2, 2, w - 2, h - 2, fill=dark, width=0)
        self.create_rectangle(2, 2, w - 4, h - 4, fill=light, width=0)
        self.create_rectangle(4, 4, w - 4, h - 4, fill=face, width=0)
        x, y = w // 2, h // 2 + (2 if press else 0)
        if on:
            self.create_text(x + 2, y + 2, text=text, font=ui_font(), fill="#202020")
        self.create_text(x, y, text=text, font=ui_font(),
                         fill="#ffffa0" if on and self._over else "#ffffff" if on else "#8c8c8c")


class BlockTabs(StoneBox):
    """Fila de botones de los que solo uno queda elegido (en verde)."""

    def __init__(self, parent, values: list[str], variable: tk.StringVar) -> None:
        super().__init__(parent)
        self.variable, self.buttons = variable, {}
        for column, value in enumerate(values):
            button = BlockButton(self, value, lambda v=value: variable.set(v))
            button.grid(row=0, column=column, sticky="ew")
            self.grid_columnconfigure(column, weight=1)
            self.buttons[value] = button
        variable.trace_add("write", lambda *_: self.sync())
        self.sync()

    def sync(self) -> None:
        for value, button in self.buttons.items():
            button.configure(style="green" if value == self.variable.get() else "gray")

    def configure(self, **options) -> None:
        if "state" in options:
            for button in self.buttons.values():
                button.configure(state=options["state"])
        else:
            super().configure(**options)


class BlockCheck(StoneBox):
    """Casilla o círculo con su texto al lado."""

    def __init__(self, parent, text: str, checked, command, round_: bool = False) -> None:
        super().__init__(parent, height=24, width=self._needed(text),
                         cursor="hand2")
        self._text, self._checked, self._command = text, checked, command
        self._round, self._state = round_, "normal"
        self.bind("<Button-1>", lambda _e: self.invoke())

    @staticmethod
    def _needed(text: str) -> int:
        return 34 + len(tr(text)) * FONT_SIZE * 2 // 3

    def retranslate(self) -> None:
        super().configure(width=self._needed(self._text))
        self.write()

    def invoke(self) -> None:
        if self._state == "normal":
            self._command()

    def configure(self, **options) -> None:
        self._state = options.pop("state", self._state)
        self.write()
        if options:
            super().configure(**options)

    def paint(self, force: bool = False) -> None:
        if self.winfo_exists():
            self.write()
            super().paint(force)

    def write(self) -> None:
        self.delete("text")
        on = self._state == "normal"
        shape = self.create_oval if self._round else self.create_rectangle
        shape(1, 2, 21, 22, fill="#101010", outline="#b4b4b4" if on else "#6a6a6a",
              width=2, tags="text")
        if self._checked():
            shape(6, 7, 16, 17, fill="#6cc164", width=0, tags="text")
        if on:
            self.create_text(32, 3, anchor="nw", text=tr(self._text), font=ui_font(),
                             fill="#151515", tags="text")
        self.create_text(30, 1, anchor="nw", text=tr(self._text), font=ui_font(),
                         fill="#ffffff" if on else "#8c8c8c", tags="text")


def block_entry(parent, variable: tk.StringVar) -> ctk.CTkEntry:
    return ctk.CTkEntry(parent, textvariable=variable, height=32, corner_radius=0,
                        border_width=2, border_color="#a0a0a0", fg_color="#000000",
                        text_color="#ffffff", font=ctk.CTkFont(FONT_FAMILY, FONT_SIZE))


class ListWindow(ctk.CTkToplevel):
    """Ventana con buscador y una lista con miniaturas."""

    def __init__(self, app: "App", title: str, columns: dict[str, str]) -> None:
        super().__init__(app)
        self.app = app
        self.title(tr(title))
        self.geometry("640x600")
        self.minsize(600, 400)
        self.grid_columnconfigure(0, weight=1)
        self.grid_rowconfigure(1, weight=1)
        self.photos: dict[str, ImageTk.PhotoImage] = {}

        self.query = tk.StringVar()
        self.configure(fg_color=StoneBox.COLOR)
        back = StoneBox(self)
        back.place(x=0, y=0, relwidth=1, relheight=1)
        search = StoneBox(self)
        search.grid(row=0, column=0, sticky="ew", padx=12, pady=(12, 6))
        search.grid_columnconfigure(1, weight=1)
        StoneLabel(search, "Buscar", wrap=False).grid(row=0, column=0, padx=(0, 8))
        self.entry = block_entry(search, self.query)
        self.entry.grid(row=0, column=1, sticky="ew")

        style = ttk.Style(self)
        style.theme_use("clam")
        style.configure("Skins.Treeview", rowheight=56, background="#2b2b2b",
                        fieldbackground="#2b2b2b", foreground="#ffffff", borderwidth=0,
                        font=ui_font())
        style.map("Skins.Treeview", background=[("selected", "#2f6b4f")])
        style.configure("Skins.Treeview.Heading", background="#4a4a4a",
                        foreground="#ffffff", borderwidth=0, font=ui_font())
        box = ctk.CTkFrame(self, fg_color="#2b2b2b", corner_radius=0)
        box.grid(row=1, column=0, sticky="nsew", padx=12)
        box.grid_columnconfigure(0, weight=1)
        box.grid_rowconfigure(0, weight=1)
        self.tree = ttk.Treeview(box, style="Skins.Treeview", columns=list(columns),
                                 selectmode="extended")
        self.tree.heading("#0", text="Skin", anchor="w")
        self.tree.column("#0", width=260)
        for key, text in columns.items():
            self.tree.heading(key, text=tr(text))
            self.tree.column(key, width=112, anchor="center", stretch=False)
        self.tree.grid(row=0, column=0, sticky="nsew")
        bar = ctk.CTkScrollbar(box, command=self.tree.yview)
        bar.grid(row=0, column=1, sticky="ns")
        self.tree.configure(yscrollcommand=bar.set)

        self.buttons = StoneBox(self)
        self.buttons.grid(row=2, column=0, sticky="ew", padx=12, pady=12)
        self.query.trace_add("write", lambda *_: self.fill())

    def thumbnail(self, key: str, skin: Image.Image, slim: bool) -> ImageTk.PhotoImage:
        if key not in self.photos:
            back = Image.new("RGBA", (32, 52), (58, 62, 70, 255))
            back.alpha_composite(render_front(skin, slim).resize(
                (24, 48), Image.Resampling.NEAREST), (4, 2))
            self.photos[key] = ImageTk.PhotoImage(back, master=self)
        return self.photos[key]

    def matches(self, text: str) -> bool:
        def plain(value: str) -> str:
            value = unicodedata.normalize("NFKD", value.lower())
            return "".join(c for c in value if c.isalnum())
        return plain(self.query.get()) in plain(text)

    def fill(self) -> None:
        raise NotImplementedError


class PickerWindow(ListWindow):
    """Elegir qué skins de la carpeta se exportan."""

    def __init__(self, app: "App") -> None:
        super().__init__(app, "Elegir skins", {"on": "Exportar", "model": "Brazos"})
        for text, value in (("Marcar todo", True), ("Quitar todo", False)):
            BlockButton(self.buttons, text, lambda v=value: self.mark(v)).pack(
                side="left", padx=(0, 8))
        self.count = StoneLabel(self.buttons, wrap=False)
        self.count.pack(side="right")
        self.tree.bind("<Button-1>", self.on_click)
        self.tree.bind("<<TreeviewSelect>>", self.on_select)
        self.tree.bind("<space>", self.on_space)
        self.fill()

    def values(self, item: Item) -> tuple[str, str]:
        return tr("Sí") if item.chosen else "-", "3px" if item.model == MODEL_ALEX else "4px"

    def fill(self) -> None:
        self.tree.delete(*self.tree.get_children())
        for i, item in enumerate(self.app.batch):
            if self.matches(item.name + item.path.stem):
                photo = self.thumbnail(str(i), item.skin, item.model == MODEL_ALEX)
                self.tree.insert("", "end", iid=str(i), text="  " + item.name,
                                 image=photo, values=self.values(item))
        self.update_count()

    def update_row(self, index: int) -> None:
        if self.tree.exists(str(index)):
            item = self.app.batch[index]
            self.tree.item(str(index), text="  " + item.name, values=self.values(item))

    def update_count(self) -> None:
        chosen = sum(item.chosen for item in self.app.batch)
        self.count.configure(text=f"{chosen} de {len(self.app.batch)}")

    def toggle(self, rows, value: bool | None = None) -> None:
        for row in rows:
            item = self.app.batch[int(row)]
            item.chosen = not item.chosen if value is None else value
            self.update_row(int(row))
        self.update_count()
        self.app._refresh()

    def mark(self, value: bool) -> None:
        self.toggle(self.tree.get_children(), value)

    def on_click(self, event) -> str | None:
        row = self.tree.identify_row(event.y)
        if row and self.tree.identify_column(event.x) == "#1":
            self.toggle([row])
            return "break"
        return None

    def on_space(self, _event) -> str:
        self.toggle(self.tree.selection())
        return "break"

    def on_select(self, _event) -> None:
        selected = self.tree.selection()
        if len(selected) == 1 and int(selected[0]) != self.app.index:
            self.app._show(int(selected[0]))


class ManagerWindow(ListWindow):
    """Ver, quitar o recuperar las skins que ya están en la SD."""

    def __init__(self, app: "App", folder: Path, where: str,
                 kind: BaseList = BASE_LIST) -> None:
        super().__init__(app, f"Skins en la SD · {where}", {"model": "Brazos"})
        self.folder, self.kind = folder, kind
        self.skins = list_added(folder, kind)
        BlockButton(self.buttons, "Quitar", self.on_remove, "red").pack(side="left", padx=(0, 8))
        BlockButton(self.buttons, "Guardar PNG…", self.on_save_png).pack(side="left")
        self.count = StoneLabel(self.buttons, wrap=False)
        self.count.pack(side="right")
        self.fill()

    def fill(self) -> None:
        self.tree.delete(*self.tree.get_children())
        for file_id, name, slim in self.skins:
            if not self.matches(name + file_id):
                continue
            options = {}
            try:
                skin = read_3dst(self.folder / f"{file_id}.3dst")
                if skin.size == (SKIN_SIZE, SKIN_SIZE):
                    options["image"] = self.thumbnail(file_id, skin, slim)
                label = "  " + name
            except SkinError:
                label = tr(f"  {name}  (falta la textura)")
            self.tree.insert("", "end", iid=file_id, text=label,
                             values=("3px" if slim else "4px",), **options)
        self.count.configure(text=f"{len(self.skins)} añadidas")

    def selected(self) -> list[str]:
        chosen = list(self.tree.selection())
        if not chosen:
            messagebox.showinfo(APP_NAME, "Selecciona primero una o más skins. "
                                "Con Ctrl o Mayús puedes elegir varias.", parent=self)
        return chosen

    def on_remove(self) -> None:
        chosen = self.selected()
        if not chosen:
            return
        sample = ", ".join(chosen[:8]) + ("…" if len(chosen) > 8 else "")
        if not messagebox.askyesno(
                APP_NAME, f"¿Quitar {len(chosen)} de la SD?\n\n{sample}\n\n"
                "Se borrarán de la SD; tus PNG no se tocan.", parent=self):
            return
        try:
            remove_skins(self.folder, chosen, self.kind)
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)
        try:
            self.skins = list_added(self.folder, self.kind)
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)
        self.fill()

    def on_save_png(self) -> None:
        chosen = self.selected()
        if not chosen:
            return
        target = filedialog.askdirectory(parent=self, mustexist=True,
                                         title="¿Dónde guardo los PNG?")
        if not target:
            return
        saved, failed = 0, []
        for file_id in chosen:
            try:
                save_png(read_3dst(self.folder / f"{file_id}.3dst"),
                         free_path(Path(target) / f"{file_id}.png"))
                saved += 1
            except SkinError:
                failed.append(file_id)
        text = f"PNG guardados: {saved}."
        if failed:
            text += "\nNo se pudieron convertir: " + ", ".join(failed)
        messagebox.showinfo(APP_NAME, text, parent=self)


class SplitWindow(ctk.CTkToplevel):
    """Pide un nombre para cada paquete cuando hay demasiadas skins para uno."""

    def __init__(self, app: "App", title: str, groups: list[list[tuple]], done) -> None:
        super().__init__(app)
        self.groups, self.done = groups, done
        self.title(tr("Nombrar paquetes"))
        self.geometry("660x520")
        self.minsize(600, 360)
        self.configure(fg_color=StoneBox.COLOR)
        StoneBox(self).place(x=0, y=0, relwidth=1, relheight=1)
        self.grid_columnconfigure(0, weight=1)
        self.grid_rowconfigure(1, weight=1)
        total = sum(map(len, groups))
        StoneLabel(self, f"Son {total} skins: salen {len(groups)} paquetes de hasta {PACK_MAX}. "
                         "Ponle nombre a cada uno:").grid(
            row=0, column=0, sticky="ew", padx=14, pady=(12, 8))
        rows = ctk.CTkScrollableFrame(self, fg_color="#2b2b2b", corner_radius=0)
        rows.grid(row=1, column=0, sticky="nsew", padx=14)
        rows.grid_columnconfigure(0, weight=1)
        self.names = []
        for i, group in enumerate(groups):
            name = tk.StringVar(value=f"{title[:35].strip()} {i + 1}")
            self.names.append(name)
            text = f"{i + 1}. {len(group)} skins: {group[0][0][:16]} a {group[-1][0][:16]}"
            ctk.CTkLabel(rows, text=tr(text), anchor="w", text_color="#c8c8c8",
                         font=ctk.CTkFont(FONT_FAMILY, FONT_SIZE)).grid(
                row=i * 2, column=0, sticky="ew", padx=8, pady=(8, 2))
            block_entry(rows, name).grid(row=i * 2 + 1, column=0, sticky="ew", padx=8)
        buttons = StoneBox(self, 2)
        buttons.grid(row=2, column=0, sticky="ew", padx=14, pady=12)
        BlockButton(buttons, "Cancelar", self.destroy).grid(row=0, column=0, sticky="ew")
        BlockButton(buttons, "Exportar", self.accept, "green").grid(
            row=0, column=1, sticky="ew", padx=(4, 0))
        self.transient(app)
        self.after(150, self._focus)

    def _focus(self) -> None:
        if self.winfo_exists():
            self.lift()
            self.grab_set()

    def accept(self) -> None:
        folders: set[str] = set()
        try:
            for name in self.names:
                title, folder = pack_names(name.get())
                if folder.lower() in folders:
                    raise SkinError(f"El nombre «{title}» está repetido. Cada paquete necesita uno distinto.")
                folders.add(folder.lower())
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)
            return
        if self.done([name.get() for name in self.names], self):
            self.destroy()


class EditorWindow(ctk.CTkToplevel):
    """Editor de skins: se pinta en la plantilla o sobre el modelo 3D."""
    ZOOM = 8
    VIEW = (300, 286)
    SCALE = 8
    TOOLS = ("Lápiz", "Borrador", "Cubeta", "Cuentagotas", "Voltear")
    PALETTE = (
        "#000000", "#3b3b3b", "#7a7a7a", "#bdbdbd", "#ffffff", "#5b3a1e", "#8a5a2b", "#c68642",
        "#e0ac69", "#ffdbac", "#7a1010", "#d32f2f", "#ff7043", "#ffb300", "#ffeb3b", "#c0ca33",
        "#1b5e20", "#43a047", "#26c6da", "#1e88e5", "#0d2a6b", "#6a1b9a", "#d81b60", "#f8a5c2")

    def __init__(self, app: "App") -> None:
        super().__init__(app)
        self.app = app
        self.title(tr("Editor de skins"))
        self.geometry("1020x690")
        self.minsize(1000, 680)
        self.configure(fg_color=StoneBox.COLOR)
        self.yaw, self.pitch = -0.5, 0.2
        self.color = "#d32f2f"
        self.history: list[bytes] = []
        self.future: list[bytes] = []
        self.item: Item | None = None
        self.changed = False
        self._last: tuple[int, int] | None = None
        self._turn: tuple[int, int] | None = None
        self._stroke = False
        self._pending = False
        self.quads: list = []

        self.tool = tk.StringVar(value=self.TOOLS[0])
        self.texture = tk.StringVar(value=TEXTURES[0])
        self.thickness = tk.StringVar(value="1")
        self.symmetry = False
        self.name = tk.StringVar(value=tr("Mi skin"))
        self.model = tk.StringVar(value=MODEL_STEVE)
        self.outer = True
        self.skin = blank_skin(False)
        if app.skin is not None:
            self.skin = app.skin.copy()
            self.model.set(MODEL_ALEX if app._draw_slim() else MODEL_STEVE)
            self.name.set(app.new_name.get() or app.source.stem)
            if app.batch:
                self.item = app.batch[app.index]

        self._build()
        self.update_idletasks()
        self.geometry(f"1020x{max(680, self.winfo_reqheight() + 4)}")
        self._update_faces()
        self.refresh()
        self.protocol("WM_DELETE_WINDOW", self.close)
        for keys, action in ((("z",), self.undo), (("y", "Z"), self.redo)):
            for key in keys:
                self.bind(f"<Control-{key}>", lambda _e, a=action: a())
                if sys.platform == "darwin":
                    self.bind(f"<Command-{key}>", lambda _e, a=action: a())

    def _build(self) -> None:
        StoneBox(self).place(x=0, y=0, relwidth=1, relheight=1)
        left = StoneBox(self)
        left.grid(row=0, column=0, padx=(14, 7), pady=12, sticky="n")
        BlockTabs(left, list(self.TOOLS), self.tool).pack(fill="x", pady=(0, 4))
        BlockTabs(left, list(TEXTURES), self.texture).pack(fill="x", pady=(0, 6))
        side = SKIN_SIZE * self.ZOOM
        self.sheet = tk.Canvas(left, width=side, height=side, highlightthickness=0,
                               bg="#2e3239", cursor="crosshair")
        self.sheet.pack()
        brush = StoneBox(left)
        brush.pack(fill="x", pady=(6, 0))
        StoneLabel(brush, "Grosor", wrap=False).grid(row=0, column=0, padx=(0, 6))
        BlockTabs(brush, ["1", "2", "3", "4"], self.thickness).grid(row=0, column=1)
        brush.grid_columnconfigure(2, weight=1)
        self.symmetry_check = BlockCheck(brush, "Espejo", lambda: self.symmetry,
                                         self.toggle_symmetry)
        self.symmetry_check.grid(row=0, column=2, padx=14)
        BlockButton(brush, "Voltear todo", self.flip_all).grid(row=0, column=3)
        self.where = StoneLabel(left, "Pinta aquí o directamente sobre el modelo.")
        self.where.pack(fill="x", pady=(6, 0))

        self.grid_columnconfigure(1, weight=1)
        right = StoneBox(self)
        right.grid(row=0, column=1, padx=(7, 14), pady=12, sticky="new")
        right.grid_columnconfigure(0, weight=1)
        self.view = tk.Canvas(right, width=self.VIEW[0], height=self.VIEW[1],
                              highlightthickness=0, bg="#2e3239", cursor="crosshair")
        self.view.grid(row=0, column=0)
        options = StoneBox(right, 2)
        options.grid(row=1, column=0, sticky="ew", pady=(6, 0))
        self.arms = []
        for column, (value, text) in enumerate(((MODEL_STEVE, "Steve (4px)"),
                                                (MODEL_ALEX, "Alex (3px)"))):
            check = BlockCheck(options, text, lambda v=value: self.model.get() == v,
                               lambda v=value: self.set_model(v), round_=True)
            check.grid(row=0, column=column, sticky="ew")
            self.arms.append(check)
        self.outer_check = BlockCheck(right, "Ver capa exterior", lambda: self.outer,
                                      self.toggle_outer)
        self.outer_check.grid(row=2, column=0, sticky="ew", pady=(4, 6))

        colors = StoneBox(right)
        colors.grid(row=3, column=0, sticky="ew")
        self.swatch = tk.Canvas(colors, width=64, height=64, highlightthickness=2,
                                highlightbackground="#000000", cursor="hand2", bg=self.color)
        self.swatch.grid(row=0, column=0, rowspan=3, padx=(0, 8))
        self.swatch.bind("<Button-1>", lambda _e: self.ask_color())
        for i, color in enumerate(self.PALETTE):
            cell = tk.Canvas(colors, width=22, height=20, highlightthickness=1,
                             highlightbackground="#000000", bg=color, cursor="hand2")
            cell.grid(row=i // 8, column=1 + i % 8, padx=1, pady=1)
            cell.bind("<Button-1>", lambda _e, c=color: self.set_color(c))
        BlockButton(right, "Más colores…", self.ask_color, height=30).grid(
            row=4, column=0, sticky="ew", pady=(6, 0))

        steps = StoneBox(right, 2)
        steps.grid(row=5, column=0, sticky="ew", pady=(6, 0))
        self.undo_btn = BlockButton(steps, "Deshacer", self.undo, height=30)
        self.redo_btn = BlockButton(steps, "Rehacer", self.redo, height=30)
        new = BlockButton(steps, "Nueva", self.new, height=30)
        load = BlockButton(steps, "Abrir…", self.open, height=30)
        for i, button in enumerate((self.undo_btn, self.redo_btn, new, load)):
            button.grid(row=i // 2, column=i % 2, sticky="ew", padx=(4 * (i % 2), 0), pady=(0, 4))

        self.name_entry = block_entry(right, self.name)
        self.name_entry.grid(row=6, column=0, sticky="ew", pady=(2, 4))
        save = StoneBox(right, 2)
        save.grid(row=7, column=0, sticky="ew")
        BlockButton(save, "Guardar PNG", self.save_as_png).grid(row=0, column=0, sticky="ew")
        BlockButton(save, "Guardar .3dst", self.save_as_3dst).grid(
            row=0, column=1, sticky="ew", padx=(4, 0))
        BlockButton(right, "Usar en el programa", self.use, "green", height=36).grid(
            row=8, column=0, sticky="ew", pady=(4, 0))

        self.sheet.bind("<ButtonPress-1>", lambda e: self.press(self.sheet_pixel(e)))
        self.sheet.bind("<B1-Motion>", lambda e: self.drag(self.sheet_pixel(e), join=True))
        self.sheet.bind("<ButtonRelease-1>", lambda _e: self.release())
        self.sheet.bind("<Motion>", self.sheet_motion)
        self.sheet.bind("<Leave>", lambda _e: self.sheet.delete("brush"))
        for button in (2, 3):
            self.sheet.bind(f"<ButtonPress-{button}>",
                            lambda e: self.flip_face(self.sheet_pixel(e), vertical=True))
        self.view.bind("<ButtonPress-1>", self.view_press)
        self.view.bind("<B1-Motion>", self.view_drag)
        self.view.bind("<ButtonRelease-1>", lambda _e: self.release())
        self.view.bind("<Motion>", lambda e: self.describe(self.view_pixel(e)))
        for button in (2, 3):
            self.view.bind(f"<ButtonPress-{button}>", self.turn_start)
            self.view.bind(f"<B{button}-Motion>", self.turn_move)

    # -- zonas --------------------------------------------------------------
    def slim(self) -> bool:
        return self.model.get() == MODEL_ALEX

    def _update_faces(self) -> None:
        self.faces = skin_faces(self.slim())
        self.face_at = {(x, y): face for face in self.faces
                        for x in range(face[2][0], face[2][2])
                        for y in range(face[2][1], face[2][3])}
        self.mirror = mirror_map(self.slim())
        # Velo sobre lo que el juego no usa y líneas entre las caras.
        side = SKIN_SIZE * self.ZOOM
        guide = Image.new("RGBA", (side, side), (20, 20, 20, 190))
        draw = ImageDraw.Draw(guide)
        for _name, outer, box in self.faces:
            a, b, c, d = (n * self.ZOOM for n in box)
            draw.rectangle((a, b, c - 1, d - 1), fill=(0, 0, 0, 0),
                           outline=(90, 200, 255, 170) if outer else (255, 255, 255, 150))
        self.guide = guide

    def sheet_pixel(self, event) -> tuple[int, int] | None:
        x, y = event.x // self.ZOOM, event.y // self.ZOOM
        return (x, y) if 0 <= x < SKIN_SIZE and 0 <= y < SKIN_SIZE else None

    def view_pixel(self, event) -> tuple[int, int] | None:
        return pick_quad(self.quads, (event.x - self.VIEW[0] / 2) / self.SCALE,
                         (event.y - self.VIEW[1] / 2) / self.SCALE)

    def describe(self, pixel: tuple[int, int] | None) -> None:
        face = self.face_at.get(pixel)
        if face:
            text = face[0] + (" (capa exterior)" if face[1] else "")
            if self.tool.get() == "Voltear":
                text += ". Clic: a lo ancho; derecho: a lo alto."
        elif pixel:
            text = "El juego no usa esta zona."
        else:
            text = "Arrastra el fondo o usa clic derecho para girar."
        if text != self.where.cget("text"):
            self.where.configure(text=text)

    # -- dibujo -------------------------------------------------------------
    def sheet_motion(self, event) -> None:
        pixel = self.sheet_pixel(event)
        self.describe(pixel)
        self.sheet.delete("brush")
        if pixel in self.face_at and self.tool.get() in ("Lápiz", "Borrador"):
            points = self.brush(pixel)
            left, top = (min(p[i] for p in points) * self.ZOOM for i in (0, 1))
            right, bottom = ((max(p[i] for p in points) + 1) * self.ZOOM for i in (0, 1))
            for grow, color in ((1, "#000000"), (0, "#ffffff")):
                self.sheet.create_rectangle(left - grow, top - grow, right + grow, bottom + grow,
                                            outline=color, tags="brush")

    def brush(self, pixel: tuple[int, int]) -> list[tuple[int, int]]:
        """Píxeles que cubre la punta, sin pasarse a otra cara."""
        size = int(self.thickness.get())
        x, y = pixel[0] - (size - 1) // 2, pixel[1] - (size - 1) // 2
        face = self.face_at[pixel]
        return [(i, j) for i in range(x, x + size) for j in range(y, y + size)
                if self.face_at.get((i, j)) is face]

    def color_at(self, pixel: tuple[int, int]) -> tuple[int, int, int, int]:
        if self.tool.get() == "Borrador":
            return 0, 0, 0, 0
        light = texture_light(self.texture.get(), *pixel, self.face_at[pixel][2])
        return (*(min(255, int(int(self.color[i:i + 2], 16) * light)) for i in (1, 3, 5)), 255)

    def put(self, pixels) -> None:
        for pixel in pixels:
            color = self.color_at(pixel)
            self.skin.putpixel(pixel, color)
            if self.symmetry:
                self.skin.putpixel(self.mirror[pixel], color)

    def _remember(self) -> None:
        self.history.append(self.skin.tobytes())
        del self.history[:-100]
        self.future.clear()
        self.changed = True

    def press(self, pixel: tuple[int, int] | None) -> None:
        if pixel not in self.face_at:
            return
        tool = self.tool.get()
        if tool == "Cuentagotas":
            red, green, blue, alpha = self.skin.getpixel(pixel)
            if alpha:
                self.set_color(f"#{red:02x}{green:02x}{blue:02x}")
            return
        if tool == "Voltear":
            self.flip_face(pixel)
            return
        self._remember()
        if tool == "Cubeta":
            self.put(connected_pixels(self.skin, pixel, self.face_at[pixel][2]))
        else:
            self._stroke, self._last = True, pixel
            self.put(self.brush(pixel))
        self.refresh()

    def drag(self, pixel: tuple[int, int] | None, join: bool) -> None:
        if not self._stroke or pixel is None:
            return
        # En el modelo dos caras vecinas pueden estar lejos en la plantilla,
        # así que solo ahí se unen puntos cercanos.
        near = self._last and max(abs(pixel[0] - self._last[0]), abs(pixel[1] - self._last[1])) <= 4
        points = line_points(self._last, pixel) if self._last and (join or near) else [pixel]
        for point in points:
            if point in self.face_at:
                self.put(self.brush(point))
        self._last = pixel
        self.describe(pixel)
        self.refresh()

    def flip_face(self, pixel: tuple[int, int] | None, vertical: bool = False) -> None:
        if pixel not in self.face_at or self.tool.get() != "Voltear":
            return
        self._remember()
        box = self.face_at[pixel][2]
        part = self.skin.crop(box)
        self.skin.paste(ImageOps.flip(part) if vertical else ImageOps.mirror(part), box)
        self.refresh()

    def flip_all(self) -> None:
        """Refleja el personaje entero: lo de la derecha pasa a la izquierda."""
        self._remember()
        old = self.skin.copy()
        for source, target in self.mirror.items():
            self.skin.putpixel(target, old.getpixel(source))
        self.refresh()

    def toggle_symmetry(self) -> None:
        self.symmetry = not self.symmetry
        self.symmetry_check.write()

    def release(self) -> None:
        self._stroke, self._last, self._turn = False, None, None

    def view_press(self, event) -> None:
        pixel = self.view_pixel(event)
        if pixel is None:
            self.turn_start(event)
        else:
            self.press(pixel)

    def view_drag(self, event) -> None:
        if self._turn is not None:
            self.turn_move(event)
        else:
            self.drag(self.view_pixel(event), join=False)

    def turn_start(self, event) -> None:
        self._turn = (event.x, event.y)

    def turn_move(self, event) -> None:
        if self._turn is None:
            return
        self.yaw += (event.x - self._turn[0]) * 0.012
        self.pitch = max(-1.5, min(1.5, self.pitch + (event.y - self._turn[1]) * 0.012))
        self._turn = (event.x, event.y)
        self.refresh()

    def refresh(self) -> None:
        if not self._pending:
            self._pending = True
            self.after_idle(self.redraw)

    def redraw(self) -> None:
        self._pending = False
        if not self.winfo_exists():
            return
        side = SKIN_SIZE * self.ZOOM
        board = checkerboard(side, side, self.ZOOM)
        board.alpha_composite(self.skin.resize((side, side), Image.Resampling.NEAREST))
        board.alpha_composite(self.guide)
        self._sheet_photo = ImageTk.PhotoImage(board, master=self)
        self.sheet.delete("all")
        self.sheet.create_image(0, 0, anchor="nw", image=self._sheet_photo)

        self.quads = model_quads(self.skin, self.slim(), self.yaw, self.pitch, self.outer)
        width, height = self.VIEW
        model = draw_quads(self.quads, (width * 2, height * 2), self.SCALE * 2)
        back = checkerboard(width, height)
        back.alpha_composite(model.resize((width, height), Image.Resampling.BOX))
        self._view_photo = ImageTk.PhotoImage(back, master=self)
        self.view.delete("all")
        self.view.create_image(0, 0, anchor="nw", image=self._view_photo)
        self.undo_btn.configure(state="normal" if self.history else "disabled")
        self.redo_btn.configure(state="normal" if self.future else "disabled")

    # -- acciones -----------------------------------------------------------
    def set_color(self, color: str) -> None:
        self.color = color.lower()
        self.swatch.configure(bg=self.color)
        if self.tool.get() != "Cubeta":
            self.tool.set("Lápiz")

    def ask_color(self) -> None:
        color = colorchooser.askcolor(self.color, parent=self, title=tr("Elige un color"))[1]
        if color:
            self.set_color(color)

    def set_model(self, model: str) -> None:
        self.model.set(model)
        for check in self.arms:
            check.write()
        self._update_faces()
        self.refresh()

    def toggle_outer(self) -> None:
        self.outer = not self.outer
        self.outer_check.write()
        self.refresh()

    def _swap(self, source: list[bytes], target: list[bytes]) -> None:
        if source and not self._stroke:
            target.append(self.skin.tobytes())
            self.skin = Image.frombytes("RGBA", self.skin.size, source.pop())
            self.changed = True
            self.refresh()

    def undo(self) -> None:
        self._swap(self.history, self.future)

    def redo(self) -> None:
        self._swap(self.future, self.history)

    def _may_discard(self) -> bool:
        return not self.changed or messagebox.askyesno(
            APP_NAME, "Hay cambios sin guardar. ¿Descartarlos?", parent=self)

    def _start(self, skin: Image.Image, name: str, slim: bool) -> None:
        self.skin, self.item, self.changed = skin, None, False
        self.history.clear()
        self.future.clear()
        self.name.set(name)
        self.set_model(MODEL_ALEX if slim else MODEL_STEVE)

    def new(self) -> None:
        if self._may_discard():
            self._start(blank_skin(self.slim()), tr("Mi skin"), self.slim())

    def open(self) -> None:
        if not self._may_discard():
            return
        path = filedialog.askopenfilename(
            parent=self, title="Abrir skin", filetypes=[("Skins", (".png", ".3dst"))])
        if not path:
            return
        try:
            path = Path(path)
            raw = read_3dst(path) if path.suffix.lower() == ".3dst" else load_png(path)
            skin = normalize_skin(raw)[0]
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)
            return
        self._start(skin, path.stem, looks_slim(skin))

    def _save(self, extension: str, write) -> None:
        name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", self.name.get()).strip(". ") or "Mi skin"
        path = filedialog.asksaveasfilename(
            parent=self, title="Guardar skin", initialfile=name + extension,
            defaultextension=extension, filetypes=[(extension, f"*{extension}")])
        if not path:
            return
        try:
            write(Path(path))
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)
            return
        self.changed = False
        self.where.configure(text=f"Guardado: {Path(path).name}")

    def save_as_png(self) -> None:
        self._save(".png", lambda path: save_png(self.skin, path))

    def save_as_3dst(self) -> None:
        self._save(".3dst", lambda path: write_file(path, encode_3dst(self.skin)))

    def use(self) -> None:
        self.item = self.app.use_edited(
            self.skin.copy(), self.name.get().strip() or "Mi skin", self.model.get(), self.item)
        self.changed = False
        self.where.configure(text="Lista en el programa, ya puedes exportarla.")

    def close(self) -> None:
        if self._may_discard():
            self.destroy()


class App(ctk.CTk):
    PREVIEW_W, PREVIEW_H = 432, 384
    MODEL_H = 216
    HEADER_H = 86
    OK, WARN, MUTED = "#7dea8c", "#ffc861", "#c8c8c8"

    def __init__(self) -> None:
        super().__init__()
        self.title(APP_NAME)
        self.minsize(1140, 690)
        self.geometry("1160x700")
        self.logo = load_logo()
        self._icon = ImageTk.PhotoImage(make_icon(128), master=self)
        self.iconphoto(True, self._icon)

        self.skin: Image.Image | None = None
        self.raw: Image.Image | None = None
        self.source: Path | None = None
        self._photo: ImageTk.PhotoImage | None = None
        self.batch: list[Item] = []
        self.index = 0
        self.root_dir: Path | None = None
        self.picker: PickerWindow | None = None
        self.manager: ManagerWindow | None = None
        self.editor: EditorWindow | None = None
        self.splitter: SplitWindow | None = None
        self.new_version: dict | None = None
        self._busy = False
        self._was_adding = True
        self._drag: tuple[int, int] | None = None
        self._redraw_pending = False
        self.yaw, self.pitch = -0.5, 0.2

        self.mode = tk.StringVar(value=MODE_PACK)
        self.model = tk.StringVar(value=MODEL_STEVE)
        self.new_name = tk.StringVar()     # nombre de la skin que se añade
        self.pack_name = tk.StringVar(value=tr("Mis Skins"))
        self.custom_name = tk.StringVar()  # archivo que se reemplaza
        self.region = tk.StringVar(value=next(iter(REGIONS)))
        self.inverted = tk.BooleanVar(value=False)

        self._build()
        for var in (self.mode, self.model, self.new_name, self.pack_name,
                    self.custom_name, self.region):
            var.trace_add("write", lambda *_: self._refresh())
        self._refresh()
        self.detect_sd(quiet=True)
        # En Windows y Mac las líneas de texto son algo más altas que en Linux.
        self.update_idletasks()
        self.geometry(f"1160x{max(700, self.winfo_reqheight() + 28)}")

    # -- construcción -------------------------------------------------------
    @staticmethod
    def _row(parent, columns: int) -> StoneBox:
        return StoneBox(parent, columns)

    def _build(self) -> None:
        self.grid_columnconfigure(1, weight=1)
        self.grid_rowconfigure(0, minsize=self.HEADER_H)
        self.grid_rowconfigure(1, weight=1)

        # Va primero para quedar detrás de los paneles.
        self.background = tk.Canvas(self, highlightthickness=0, bg="#4a3222")
        self.background.place(x=0, y=0, relwidth=1, relheight=1)
        self.background.bind("<Configure>", self._draw_background)

        self.update_btn = BlockButton(self, f"Versión {APP_VERSION}", self.on_update, height=30)
        self.update_btn.place(relx=1.0, x=-16, y=14, anchor="ne")

        self.language = tk.StringVar(
            value=next(name for name, code in LANGUAGES.items() if code == _language))
        self.language_tabs = BlockTabs(self, list(LANGUAGES), self.language)
        self.language_tabs.place(x=16, y=14)
        self.language.trace_add("write", lambda *_: self.change_language())

        left = StoneBox(self)
        left.grid(row=1, column=0, padx=(16, 8), pady=(0, 16), sticky="ns")
        top = self._row(left, 2)
        top.pack(fill="x", padx=12, pady=(12, 4))
        BlockButton(top, "Cargar skin o ZIP", self.on_load, "green").grid(row=0, column=0, sticky="ew", padx=(0, 4))
        BlockButton(top, "Cargar carpeta", self.on_load_folder, "green").grid(row=0, column=1, sticky="ew", padx=(4, 0))

        self.edit_btn = BlockButton(left, "Dibujar o editar skin", self.on_edit, height=30)
        self.edit_btn.pack(fill="x", padx=12, pady=(0, 6))
        self.canvas = tk.Canvas(left, width=self.PREVIEW_W, height=self.PREVIEW_H,
                                highlightthickness=0, bg="#2e3239")
        self.canvas.pack(padx=12)
        self.canvas.bind("<Button-1>", self._drag_start)
        self.canvas.bind("<B1-Motion>", self._drag_move)

        nav = StoneBox(left)
        nav.pack(fill="x", padx=12, pady=(8, 0))
        nav.grid_columnconfigure(1, weight=1)
        self.prev_btn = BlockButton(nav, "Anterior", lambda: self._step(-1))
        self.prev_btn.grid(row=0, column=0)
        self.pick_btn = BlockButton(nav, "Buscar", self.on_pick, "black", width=150)
        self.pick_btn.grid(row=0, column=1, sticky="ew", padx=8)
        self.next_btn = BlockButton(nav, "Siguiente", lambda: self._step(1), "green")
        self.next_btn.grid(row=0, column=2)
        self.info = StoneLabel(left, text_color=self.MUTED)
        self.info.pack(fill="x", padx=12, pady=(6, 10))

        panel = StoneBox(self)
        panel.grid(row=1, column=1, padx=(8, 16), pady=(0, 16), sticky="nsew")
        right = StoneBox(panel)
        right.pack(fill="both", expand=True, padx=14, pady=10)
        right.grid_columnconfigure(0, weight=1)

        self._heading(right, "Qué hacer con la skin", first=True)
        BlockTabs(right, [MODE_PACK, MODE_ADD, MODE_REPLACE], self.mode).grid(sticky="ew")

        self._heading(right, "Modelo de brazos")
        models = StoneBox(right)
        models.grid_columnconfigure((0, 1, 2), weight=1)
        models.grid(sticky="ew")
        self.model_buttons = {}
        for column, (value, text) in enumerate((
            (MODEL_STEVE, "Steve (4px)"),
            (MODEL_ALEX, "Alex (3px)"),
            (MODEL_CUSTOM, "Otro archivo"),
        )):
            button = BlockCheck(models, text, lambda v=value: self.model.get() == v,
                                lambda v=value: self.model.set(v), round_=True)
            button.grid(row=0, column=column, sticky="ew")
            self.model_buttons[value] = button
        self.model_hint = StoneLabel(right)
        self.model_hint.grid(sticky="ew", pady=(4, 0))

        names = self._row(right, 2)
        names.grid(sticky="ew")
        self.name_label = self._heading(names, "")
        self.name_entry = block_entry(names, self.new_name)
        self.name_entry.grid(row=1, column=0, sticky="ew", padx=(0, 4))
        self._heading(names, "Nombre del paquete").grid(row=0, column=1, padx=(4, 0))
        self.pack_entry = block_entry(names, self.pack_name)
        self.pack_entry.grid(row=1, column=1, sticky="ew", padx=(4, 0))
        self.flip_check = BlockCheck(right, "Mi PNG ya está volteado",
                                     self.inverted.get, self._click_inverted)
        self.flip_check.grid(sticky="ew", pady=(8, 0))

        self._heading(right, "Región del juego")
        self.region_buttons = BlockTabs(right, list(REGIONS), self.region)
        self.region_buttons.grid(sticky="ew")

        self._heading(right, "Destino")
        self.dest_label = StoneLabel(right)
        self.dest_label.grid(sticky="ew")
        self.path_label = StoneLabel(right, text_color=self.MUTED)
        self.path_label.grid(sticky="ew")
        dest = self._row(right, 3)
        dest.grid(sticky="ew", pady=(6, 0))
        for column, (text, command) in enumerate((
            ("Detectar SD", self.detect_sd),
            ("Elegir carpeta…", self.choose_root),
            ("Skins en la SD…", self.on_manage),
        )):
            BlockButton(dest, text, command).grid(
                row=0, column=column, sticky="ew", padx=(0 if column == 0 else 4, 0))

        self.export_btn = BlockButton(right, "", self.on_export, "green", height=44)
        self.export_btn.grid(sticky="ew", pady=(12, 6))
        self.save_row = self._row(right, 3 if can_create_launcher() else 2)
        self.save_row.grid(sticky="ew")
        self.save_btn = BlockButton(self.save_row, "Guardar .3dst…", self.on_save_as)
        self.save_btn.grid(row=0, column=0, sticky="ew")
        self.png_btn = BlockButton(self.save_row, "Guardar PNG…", self.on_save_png)
        self.png_btn.grid(row=0, column=1, sticky="ew", padx=(4, 0))
        if can_create_launcher():
            BlockButton(self.save_row, "Crear icono", self.on_create_launcher).grid(
                row=0, column=2, sticky="ew", padx=(4, 0))
        self.status = StoneLabel(right)
        self.status.grid(sticky="ew", pady=(6, 0))

    @staticmethod
    def _heading(parent, text: str, first: bool = False) -> StoneLabel:
        label = StoneLabel(parent, text)
        label.grid(sticky="ew", pady=(0 if first else 8, 2))
        return label

    # -- estado -------------------------------------------------------------
    def _adding(self) -> bool:
        return self.mode.get() != MODE_REPLACE

    def _packing(self) -> bool:
        return self.mode.get() == MODE_PACK

    def _target(self) -> tuple[Path, str, BaseList]:
        """Carpeta de destino, descripción y tipo de lista para añadir skins."""
        if self._packing():
            title, name = pack_names(self.pack_name.get())
            return pack_folder(self.root_dir, name), title, PackList(title, name)
        region = self.region.get()
        return (sd_destination(self.root_dir, region, SKINDEFS, PACK_ADD).parent,
                f"estándar, {region}", BASE_LIST)

    def _filename(self) -> str:
        if self._adding():
            return new_skin_names(self.new_name.get())[1] + ".3dst"
        if self.model.get() == MODEL_CUSTOM:
            return clean_filename(self.custom_name.get())
        return MODEL_FILES[self.model.get()]

    def _draw_slim(self) -> bool:
        if self.model.get() == MODEL_CUSTOM:
            return self.skin is not None and looks_slim(self.skin)
        return self.model.get() == MODEL_ALEX

    def _refresh(self) -> None:
        if self._busy:
            return
        adding = self._adding()
        if self.batch:
            if adding and not self._was_adding:
                self._was_adding = True
                self._show(self.index)  # recupera nombre y modelo de esta skin
                return
            if adding:
                item = self.batch[self.index]
                item.name, item.model = self.new_name.get(), self.model.get()
                if self.picker is not None and self.picker.winfo_exists():
                    self.picker.update_row(self.index)
        self._was_adding = adding
        if adding and self.model.get() == MODEL_CUSTOM:
            slim = self.skin is not None and looks_slim(self.skin)
            self.model.set(MODEL_ALEX if slim else MODEL_STEVE)  # vuelve a llamar aquí
            return
        custom = self.model.get() == MODEL_CUSTOM

        self.model_buttons[MODEL_CUSTOM].configure(state="disabled" if adding else "normal")
        for button in self.model_buttons.values():
            button.write()
        self.name_label.configure(
            text="Nombre de la skin" if adding else "Archivo a reemplazar")
        self.name_entry.configure(
            textvariable=self.new_name if adding else self.custom_name,
            state="normal" if adding or custom else "disabled")

        packing = self._packing()
        self.pack_entry.configure(state="normal" if packing else "disabled")
        self.region_buttons.configure(state="disabled" if packing else "normal")

        total = len(self.batch)
        for button in (self.prev_btn, self.next_btn):
            button.configure(state="normal" if total > 1 else "disabled")
        self.pick_btn.configure(state="normal" if total else "disabled",
                                text=f"Buscar {self.index + 1}/{total}" if total
                                else "Buscar")

        try:
            if packing:
                folder = Path(*PACKS_DIR, pack_names(self.pack_name.get())[1])
                path = folder / self._filename()
            else:
                path = relative_path(self.region.get(), self._filename(),
                                     PACK_ADD if adding else PACK_REPLACE)
            self.path_label.configure(text=path.as_posix())
        except SkinError as exc:
            self.path_label.configure(text=str(exc))
        if self.root_dir is None:
            self.dest_label.configure(text="No hay SD detectada; se preguntará al exportar.",
                                      text_color=self.WARN)
        else:
            self.dest_label.configure(text=str(self.root_dir), text_color=self.OK)

        hint, color = "", self.MUTED
        if custom:
            hint = ("Escribe un archivo que ya exista en PVP_Warriors. El juego decide "
                    "el tipo de brazos según la skin que reemplaces.")
        elif self.skin is not None:
            slim = looks_slim(self.skin)
            if slim and self.model.get() == MODEL_STEVE:
                hint, color = ("La skin parece Slim (3px): con brazos de 4px "
                               "se verán franjas vacías."), self.WARN
            elif not slim and self.model.get() == MODEL_ALEX:
                hint, color = ("La skin parece Normal (4px): con brazos de 3px "
                               "la textura quedará desplazada."), self.WARN
            else:
                hint = "El modelo elegido coincide con la skin."
        self.model_hint.configure(text=hint, text_color=color)

        loaded = "normal" if self.skin is not None else "disabled"
        self.save_btn.configure(state=loaded)
        self.png_btn.configure(state=loaded)
        text, state = "Exportar directo a SD / Carpeta", loaded
        if adding and total:
            chosen = sum(item.chosen for item in self.batch)
            text = f"Exportar {chosen} skin{'' if chosen == 1 else 's'} a SD / Carpeta"
            if packing and chosen > PACK_MAX:
                text = f"Exportar {chosen} skins en {math.ceil(chosen / PACK_MAX)} paquetes"
            state = "normal" if chosen else "disabled"
        self.export_btn.configure(text=text, state=state)
        self._draw_preview()

    def _draw_background(self, event) -> None:
        image = tiled(DIRT_PNG, event.width, event.height).convert("RGBA")
        logo = ImageOps.contain(self.logo, (event.width, self.HEADER_H - 14),
                                Image.Resampling.LANCZOS)
        image.alpha_composite(logo, (max(0, (event.width - logo.width) // 2), 7))
        self._background_photo = ImageTk.PhotoImage(image, master=self)
        self.background.delete("all")
        self.background.create_image(0, 0, anchor="nw", image=self._background_photo)

    def _draw_preview(self) -> None:
        self._redraw_pending = False
        width, height = self.PREVIEW_W, self.PREVIEW_H
        if self.skin is None:
            board = tiled(DIRT_PNG, width, height, light=0.35)
        else:
            board = checkerboard(width, height)
            model = render_3d(self.skin, self._draw_slim(), self.yaw, self.pitch,
                              (width * 2, self.MODEL_H * 2), 11.6)
            board.alpha_composite(model.resize((width, self.MODEL_H), Image.Resampling.BOX))
            sheet = self.skin.resize((160, 160), Image.Resampling.NEAREST)
            board.alpha_composite(sheet, ((width - 160) // 2, 220))
        self._photo = ImageTk.PhotoImage(board, master=self)
        self.canvas.delete("all")
        self.canvas.create_image(0, 0, anchor="nw", image=self._photo)
        if self.skin is None:
            self.canvas.create_text(width // 2, height // 2, fill="#ffffff", font=ui_font(),
                                    text=tr("Carga una skin para verla.\nArrastra para girarla."),
                                    justify="center")

    def _drag_start(self, event) -> None:
        self._drag = (event.x, event.y)

    def _drag_move(self, event) -> None:
        if self.skin is None or self._drag is None:
            return
        self.yaw += (event.x - self._drag[0]) * 0.012
        self.pitch = max(-1.4, min(1.4, self.pitch + (event.y - self._drag[1]) * 0.012))
        self._drag = (event.x, event.y)
        if not self._redraw_pending:  # como mucho un dibujo por vuelta
            self._redraw_pending = True
            self.after_idle(self._draw_preview)

    def change_language(self) -> None:
        """Cambia todos los textos sin reiniciar ni perder lo cargado."""
        code = LANGUAGES[self.language.get()]
        if code == _language:
            return
        old_name = tr("Mis Skins")
        set_language(code)
        save_language(code)
        if self.pack_name.get() == old_name:
            self.pack_name.set(tr("Mis Skins"))
        for window in (self.picker, self.manager, self.splitter):
            if window is not None and window.winfo_exists():
                window.destroy()
        if self.editor is not None and self.editor.winfo_exists():
            self.editor.title(tr("Editor de skins"))
        pending: list[tk.Misc] = [self]
        while pending:
            widget = pending.pop()
            pending += widget.winfo_children()
            if isinstance(widget, (BlockButton, BlockCheck)):
                widget.retranslate()
            elif isinstance(widget, StoneLabel):
                widget.write()
        self._refresh()

    def _set_status(self, text: str, color: str | None = None) -> None:
        self.status.configure(text=text, text_color=color or self.MUTED)

    def _close_picker(self) -> None:
        if self.picker is not None and self.picker.winfo_exists():
            self.picker.destroy()
        self.picker = None

    # -- carga --------------------------------------------------------------
    def load_skin(self, path: str | os.PathLike) -> None:
        path = Path(path)
        raw = read_3dst(path) if path.suffix.lower() == ".3dst" else load_png(path)
        self._process(raw, path)
        self._close_picker()
        self.batch, self.index = [], 0
        self.new_name.set(unique_skin_names(path.stem, set())[0])
        self._refresh()

    def _process(self, raw: Image.Image, source: Path) -> None:
        # Internamente la skin siempre está al derecho; encode_3dst la voltea.
        upright = ImageOps.flip(raw) if self.inverted.get() else raw
        skin, notes = normalize_skin(upright)
        self.raw, self.skin, self.source = raw, skin, source
        self.info.configure(text=f"{source.name}\n{notes}")
        self._set_status("")
        if self.model.get() != MODEL_CUSTOM:
            self.model.set(MODEL_ALEX if looks_slim(skin) else MODEL_STEVE)
        self._refresh()

    def _make_item(self, path: Path, raw: Image.Image, name: str) -> Item:
        skin, notes = normalize_skin(ImageOps.flip(raw) if self.inverted.get() else raw)
        return Item(path, raw, skin, notes, name,
                    MODEL_ALEX if looks_slim(skin) else MODEL_STEVE)

    def load_many(self, sources: list[tuple[Path, "Path | bytes"]]) -> tuple[list[str], list[str]]:
        """Carga varias skins. Devuelve (omitidas, repetidas)."""
        items, skipped, repeated = [], [], []
        used: set[str] = set()
        seen: dict[bytes, str] = {}
        for label, source in sources:
            try:
                item = self._make_item(label, load_png(source), "")
            except SkinError as exc:
                skipped.append(f"{label.name}: {str(exc).splitlines()[0]}")
                continue
            item.name = unique_skin_names(label.stem, used)[0]
            pixels = item.skin.tobytes()
            if pixels in seen:
                item.chosen = False
                repeated.append(f"{label.name} es igual a {seen[pixels]}")
            else:
                seen[pixels] = label.name
            items.append(item)
        if not items:
            raise SkinError("No encontré skins válidas (.png) ahí.")
        self._close_picker()
        if not self._adding():
            self.mode.set(MODE_PACK)  # antes de asignar la lista: dispara _refresh
        self.batch = items
        self._set_status("")
        self._show(0)
        return skipped, repeated

    def load_folder(self, folder: str | os.PathLike) -> tuple[list[str], list[str]]:
        return self.load_many([(path, path) for path in find_pngs(folder)])

    def _show(self, index: int) -> None:
        self.index = index % len(self.batch)
        item = self.batch[self.index]
        self.raw, self.skin, self.source = item.raw, item.skin, item.path
        self.info.configure(text=f"{item.path.name}\n{item.notes}")
        self._busy = True  # evita guardar datos a medias en la skin
        self.new_name.set(item.name)
        self.model.set(item.model)
        self._busy = False
        self._refresh()

    def _step(self, delta: int) -> None:
        if self.batch:
            self._show(self.index + delta)

    def _load_and_report(self, loader) -> None:
        try:
            skipped, repeated = loader()
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)
            return
        parts = [f"Cargadas: {len(self.batch)}."]
        for title, lines in ((f"Omitidas: {len(skipped)}", skipped),
                             (f"Repetidas, sin marcar para exportar: {len(repeated)}", repeated)):
            if lines:
                more = f"\n… y {len(lines) - 10} más" if len(lines) > 10 else ""
                parts.append(f"{title}\n" + "\n".join(lines[:10]) + more)
        if len(parts) > 1:
            messagebox.showwarning(APP_NAME, "\n\n".join(parts), parent=self)

    def on_load(self) -> None:
        path = filedialog.askopenfilename(
            parent=self, title="Elige una skin o un ZIP",
            filetypes=[("Skins", (".png", ".zip", ".mcpack", ".3dst") + (
                (".PNG", ".ZIP") if can_create_launcher() else ())),
                ("Todos los archivos", "*")])
        if not path:
            return
        if Path(path).suffix.lower() in (".zip", ".mcpack"):
            self._load_and_report(lambda: self.load_many(read_zip(path)))
            return
        try:
            self.load_skin(path)
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)

    def on_load_folder(self) -> None:
        folder = filedialog.askdirectory(
            parent=self, mustexist=True, title="Elige la carpeta con tus skins")
        if folder:
            self._load_and_report(lambda: self.load_folder(folder))

    def _click_inverted(self) -> None:
        self.inverted.set(not self.inverted.get())
        self.flip_check.write()
        self.on_toggle_inverted()

    def on_toggle_inverted(self) -> None:
        if self.batch:
            old = self.batch
            self.batch = [self._make_item(i.path, i.raw, i.name) for i in old]
            for new, previous in zip(self.batch, old):
                new.chosen = previous.chosen
            self._close_picker()
            self._show(self.index)
        elif self.raw is not None:
            self._process(self.raw, self.source)

    def on_pick(self) -> None:
        if self.picker is None or not self.picker.winfo_exists():
            self.picker = PickerWindow(self)
        self.picker.lift()
        self.picker.after(150, self.picker.entry.focus_set)

    def on_edit(self) -> None:
        if self.editor is None or not self.editor.winfo_exists():
            self.editor = EditorWindow(self)
        self.editor.after(150, self.editor.lift)

    def use_edited(self, skin: Image.Image, name: str, model: str, item: Item | None) -> Item | None:
        """Recibe una skin del editor. Devuelve su sitio en la lista, si hay lista."""
        raw = ImageOps.flip(skin) if self.inverted.get() else skin
        if not self._adding():
            self.mode.set(MODE_PACK)
        self._close_picker()
        if self.batch:
            place = next((i for i, other in enumerate(self.batch) if other is item), None)
            new = Item(Path(f"{name}.png"), raw, skin, "hecha en el editor", name, model)
            if place is None:
                self.batch.append(new)
                place = len(self.batch) - 1
            else:
                self.batch[place] = new
            self._show(place)
            return new
        self._process(raw, Path(f"{name}.png"))
        self.new_name.set(name)
        self.model.set(model)
        return None

    # -- actualizaciones ----------------------------------------------------
    def _in_background(self, work, done) -> None:
        """Ejecuta «work» sin congelar la ventana y luego llama done(resultado, error)."""
        box: list = []

        def run() -> None:
            try:
                box.append((work(), None))
            except SkinError as exc:
                box.append((None, exc))
            except Exception as exc:
                box.append((None, SkinError(f"Error inesperado: {exc}")))

        def poll() -> None:
            if box:
                done(*box[0])
            else:
                self.after(150, poll)

        threading.Thread(target=run, daemon=True).start()
        self.after(150, poll)

    def look_for_update(self, quiet: bool = False) -> None:
        def done(info: dict | None, error: SkinError | None) -> None:
            self.update_btn.configure(state="normal", text=f"Versión {APP_VERSION}")
            if info:
                self.new_version = info
                self.update_btn.configure(text=f"Actualizar a {info['version']}", style="green")
                if not quiet:
                    self.on_update()
            elif not quiet:
                messagebox.showinfo(APP_NAME, str(error) if error else
                                    f"Ya tienes la última versión ({APP_VERSION}).", parent=self)

        self.update_btn.configure(state="disabled", text="Buscando…")
        self._in_background(find_update, done)

    def on_update(self) -> None:
        info = self.new_version
        if info is None:
            self.look_for_update()
            return
        notes = f"\n\n{info['notes']}" if info["notes"] else ""
        if info["runtime"] > RUNTIME:
            page = f"https://github.com/{UPDATE_REPO}/releases/latest"
            if messagebox.askyesno(
                    APP_NAME, f"La versión {info['version']} necesita descargar el programa "
                    f"completo.{notes}\n\n¿Abrir la página?\n{page}", parent=self):
                webbrowser.open(page)
            return
        if not messagebox.askyesno(
                APP_NAME, f"¿Instalar la versión {info['version']}? Tienes la {APP_VERSION}.{notes}",
                parent=self):
            return

        def done(_result, error: SkinError | None) -> None:
            self.update_btn.configure(state="normal", text=f"Actualizar a {info['version']}")
            if error:
                messagebox.showerror(APP_NAME, str(error), parent=self)
            elif messagebox.askyesno(APP_NAME, "Actualización lista. ¿Reiniciar ahora?\n\n"
                                     "Las skins cargadas se cierran; tus archivos no cambian.",
                                     parent=self):
                self.restart()
            else:
                self.update_btn.configure(text="Lista al reiniciar", state="disabled")

        self.update_btn.configure(state="disabled", text="Descargando…")
        self._in_background(lambda: install_update(info), done)

    def restart(self) -> None:
        editor = self.editor
        if editor is not None and editor.winfo_exists() and not editor._may_discard():
            self.update_btn.configure(text="Lista al reiniciar", state="disabled")
            return
        env = {k: v for k, v in os.environ.items()
               if k not in ("FONTCONFIG_FILE", "SKIN_CONVERTER_SOURCE")}
        env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
        try:
            subprocess.Popen(program_command(), env=env, close_fds=True)
        except OSError as exc:
            messagebox.showerror(APP_NAME, f"Cierra y abre el programa a mano.\n({exc})", parent=self)
            return
        self.destroy()

    # -- destino ------------------------------------------------------------
    def detect_sd(self, quiet: bool = False) -> None:
        found = find_sd_cards()
        if len(found) == 1:
            self.root_dir = found[0]
            if not quiet:
                self._set_status("SD detectada.", self.OK)
        elif not quiet:
            if found:
                text = "Hay varias SD de 3DS conectadas; usa «Elegir carpeta…»."
            else:
                text = ("No encontré una SD de 3DS. Ábrela en el administrador de archivos "
                        "y vuelve a intentarlo, o usa «Elegir carpeta…».")
            self._set_status(text, self.WARN)
        self._refresh()

    def choose_root(self) -> bool:
        root = filedialog.askdirectory(
            parent=self, mustexist=True,
            title="Elige la raíz de la tarjeta SD (o cualquier carpeta)")
        if root:
            self.root_dir = Path(root)
            self._refresh()
        return bool(root)

    def _ensure_root(self) -> bool:
        if self.root_dir is not None and not self.root_dir.is_dir():
            self.root_dir = None  # la SD se desconectó
            self._refresh()
        return self.root_dir is not None or self.choose_root()

    def on_manage(self) -> None:
        if not self._ensure_root():
            return
        if self.manager is not None and self.manager.winfo_exists():
            self.manager.destroy()
        try:
            folder, where, kind = self._target()
            if not list_added(folder, kind):
                text = f"Todavía no hay skins añadidas en:\n{folder}"
                if self._packing() and folder.parent.is_dir():
                    others = sorted(p.parent.name for p in folder.parent.glob(f"*/{PACK_LIST}"))
                    if others:
                        text += ("\n\nPara ver otro paquete, escribe su nombre en «Nombre del "
                                 "paquete»:\n" + ", ".join(others))
                messagebox.showinfo(APP_NAME, text, parent=self)
                return
            self.manager = ManagerWindow(self, folder, where, kind)
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)

    # -- exportación --------------------------------------------------------
    def on_export(self) -> None:
        try:
            if not (self._adding() and self.batch):
                self._filename()  # valida el nombre antes de preguntar
            if self._packing():
                pack_names(self.pack_name.get())
            if not self._ensure_root():
                return
            if self._adding():
                self._export_new()
            else:
                self._export_replace()
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)

    def _export_replace(self) -> None:
        filename = self._filename()
        dest = sd_destination(self.root_dir, self.region.get(), filename)
        if dest.exists() and not messagebox.askyesno(
                APP_NAME, f"Ya existe {filename} en esa ruta. ¿Reemplazarlo?", parent=self):
            return
        write_file(dest, encode_3dst(self.skin))
        self._set_status(f"Guardado y verificado:\n{dest}", self.OK)
        messagebox.showinfo(
            APP_NAME,
            f"Skin exportada:\n{dest}\n\n"
            "En la consola, activa «Enable game patching» en Luma3DS "
            "(mantén SELECT al encender) y elige en el juego la skin "
            "reemplazada del paquete PVP Warriors.",
            parent=self)

    def _export_new(self) -> None:
        if self.batch:
            used: set[str] = set()
            chosen = [(*unique_skin_names(i.name, used), i.model, i.skin)
                      for i in self.batch if i.chosen]
        else:
            chosen = [(*new_skin_names(self.new_name.get()), self.model.get(), self.skin)]

        if not self._packing():
            self._write_lists([(*self._target(), chosen)], self)
        elif len(chosen) <= PACK_MAX:
            self._export_packs([self.pack_name.get()], [chosen], self)
        else:
            groups = [chosen[i:i + PACK_MAX] for i in range(0, len(chosen), PACK_MAX)]
            title = pack_names(self.pack_name.get())[0]
            if self.splitter is not None and self.splitter.winfo_exists():
                self.splitter.destroy()
            self.splitter = SplitWindow(
                self, title, groups, lambda names, window: self._export_packs(names, groups, window))

    def _export_packs(self, names: list[str], groups: list[list[tuple]], window) -> bool:
        """Guarda un paquete por grupo. Devuelve False si hay que corregir algo."""
        try:
            targets = []
            for name, group in zip(names, groups):
                title, folder = pack_names(name)
                targets.append((pack_folder(self.root_dir, folder), title,
                                PackList(title, folder), group))
            return self._write_lists(targets, window)
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=window)
            return False

    def _write_lists(self, targets: list[tuple], window) -> bool:
        """Registra y guarda cada grupo. Comprueba todo antes de escribir nada."""
        plans, repeated = [], []
        for folder, where, kind, group in targets:
            defs = kind.load(folder)
            repeated += [file_id for name, file_id, model, _ in group
                         if not register_skin(defs, name, file_id, model, kind)]
            if isinstance(kind, PackList) and len(defs["skins"]) > PACK_MAX:
                raise SkinError(
                    f"El paquete «{where}» ya tiene skins y quedaría con {len(defs['skins'])}; "
                    f"el máximo es {PACK_MAX}. Usa otro nombre o quita algunas en «Skins en la SD…».")
            plans.append((folder, kind, defs, group))
        if repeated:
            sample = ", ".join(repeated[:5]) + ("…" if len(repeated) > 5 else "")
            if not messagebox.askyesno(
                    APP_NAME, f"Ya están en la lista ({len(repeated)}): {sample}\n\n¿Actualizarlas?",
                    parent=window):
                return False

        count, saved = sum(len(target[3]) for target in targets), 0
        for folder, kind, defs, group in plans:
            def progress(done: int, _total: int, before: int = saved) -> None:
                self._set_status(f"Guardando {before + done} de {count}…")
                self.update_idletasks()

            add_skins(folder, [(f"{file_id}.3dst", encode_3dst(skin))
                               for _, file_id, _, skin in group], defs, progress, kind)
            saved += len(group)

        done = "1 skin guardada y verificada" if count == 1 else f"{count} skins guardadas y verificadas"
        self._set_status(f"{done}.", self.OK)
        packs = [where for _, where, kind, _ in targets if isinstance(kind, PackList)]
        place = plans[0][0] if len(plans) == 1 else plans[0][0].parent
        if packs:
            names = ", ".join(packs[:8]) + ("…" if len(packs) > 8 else "")
            advice = f"En el juego, con el mod 1.10, busca: {names}."
        else:
            advice = ("Activa «Enable game patching» en Luma3DS y búscalas en el paquete "
                      "estándar, junto a Steve y Alex. Con el mod 1.10 esto no funciona: "
                      "usa el modo de paquete.")
        messagebox.showinfo(
            APP_NAME, f"{done} en:\n{place}\n\n{advice}\n\n"
            "Copia las carpetas completas, con su lista incluida. "
            "Para quitar alguna skin, usa «Skins en la SD…».", parent=window)
        return True

    def on_save_as(self) -> None:
        try:
            path = filedialog.asksaveasfilename(
                parent=self, title="Guardar .3dst", initialfile=self._filename(),
                defaultextension=".3dst", filetypes=[("Textura 3DST", "*.3dst")])
            if path:
                write_file(Path(path), encode_3dst(self.skin))
                self._set_status(f"Guardado y verificado:\n{path}", self.OK)
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)

    def on_save_png(self) -> None:
        path = filedialog.asksaveasfilename(
            parent=self, title="Guardar PNG", initialfile=f"{self.source.stem}.png",
            defaultextension=".png", filetypes=[("Imagen PNG", "*.png")])
        if not path:
            return
        try:
            save_png(self.skin, Path(path))
            self._set_status(f"PNG guardado:\n{path}", self.OK)
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)

    def on_create_launcher(self) -> None:
        try:
            create_launcher()
        except SkinError as exc:
            messagebox.showerror(APP_NAME, str(exc), parent=self)
            return
        messagebox.showinfo(
            APP_NAME, f"Listo: busca «{APP_NAME}» en el menú de aplicaciones.\n\n"
            "Si mueves o renombras el programa, vuelve a crear el icono.", parent=self)


# Logo del programa (PNG en base64), para que todo quepa en un solo archivo.
LOGO_PNG = """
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
"""

# Monocraft, de Idrees Hassan (https://github.com/IdreesInc/Monocraft), reducida a
# los caracteres latinos. Copyright (c) 2022, Idrees Hassan. Licencia SIL Open Font
# License 1.1: https://openfontlicense.org
FONT_TTF = """
AAEAAAAOAIAAAwBgR0RFRgARAMQAADV4AAAAFkdQT1MAGQAMAAA1kAAAABBHU1VC2QvZAQAANaAAAAAgT1MvMjXuu84AADNIAAAA
YGNtYXBEXknkAAAzqAAAAGRnYXNw//8AAwAANXAAAAAIZ2x5ZihwZ6kAAADsAAAuxmhlYWSD08vdAAAxYAAAADZoaGVhXxOqsgAA
MyQAAAAkaG10eAv0CJQAADGYAAABimxvY2EzgieQAAAv1AAAAYptYXhwAM4B9QAAL7QAAAAgbmFtZReQMWwAADQMAAABRHBvc3T/
pAAzAAA1UAAAACAAAgDwAAABaANIAAMABwAANxEzEQc1MxXweHh48AJY/ajweHgAAgB4AlgB4ANIAAMABwAAATUzFSE1MxUBaHj+
mHgCWPDw8PAAAgAAAAACWANIAAMAHwAAEzM1IwM1IzUzNSM1MzUzFTM1MxUzFSMVMxUjFSM1IxXweHh4eHh4eHh4eHh4eHh4eAFo
eP4g8Hh4ePDw8PB4eHjw8PAAAQAAAAACWANIABsAADM1IzUhNSE1IzUzNTM1MxUzFSEVIRUzFSMVIxXw8AHg/ph4eHh48P4gAWh4
eHh4eHh4eHh4eHh4eHh4eAADAAAAAAJYA0gAAwAHABsAABE1MxUBNTMVITUzNTM1MzUzNTMVIxUjFSMVIxV4AWh4/ah4eHh4eHh4
eHgCWPDw/ajw8HjwePB4ePB48HgAAAEAAAAAAlgDSAAnAAA3IzUzNTM1MzUjFSM1MzUzFTMVIxUzNTMVIxUzFSM1IxUjNTM1IzUj
eHh4eHh4eHh4eHh4eHh4eHjw8Hh4ePB4eHh4eHh4ePB4ePB4eHh4eHgAAAEA8AJYAWgDSAADAAATNTMV8HgCWPDwAAEAeAAAAeAD
SAATAAAhNSM1IxEzNTM1MxUjFSMRMxUzFQFoeHh4eHh4eHh4eHgBaHh4eHj+mHh4AAABAHgAAAHgA0gAEwAAMzUzNTMRIzUjNTMV
MxUzESMVIxV4eHh4eHh4eHh4eHgBaHh4eHj+mHh4AAEAeAHgAeADSAATAAATNTM1IzUzFTM1MxUjFTMVIzUjFXh4eHh4eHh4eHgB
4Hh4eHh4eHh4eHgAAQAAAHgCWALQAAsAADc1IzUzNTMVMxUjFfDw8Hjw8HjwePDwePAAAAEAeAAAAWgA8AAHAAAzNTM1MxUjFXh4
eHh4eHh4AAEAAAFoAlgB4AADAAARNSEVAlgBaHh4AAEA8AAAAWgAeAADAAAzNTMV8Hh4eAABAAAAAAJYA0gAEwAAMTUzNTM1MzUz
NTMVIxUjFSMVIxV4eHh4eHh4eHh48HjweHjwePB4AAABAAAAAAJYA0gAGwAANyMRMxEzNTM1MzUhNSEVMxEjFSE1IREjFSMVI3h4
eHh4eP6YAWh4eP6YAWh4eHh4Alj+mHh4eHh4/ah4eAFoeHgAAAEAAAAAAlgDSAALAAAxNTMRIzUzNTMRMxXweHh48HgB4Hh4/TB4
AAABAAAAAAJYA0gAGwAAMTUzNTM1MzUhFSM1MzUhFTMVIxUjFSMVITUzFXh48P6YeHgBaHh48HgBaHjweHjweHh4ePB4eHh48AAB
AAAAAAJYA0gAGwAAMzUjNTMVITUjNTM1IRUjNTM1IRUzFSMVMxUjFXh4eAFo8PD+mHh4AWh4eHh4eHh48HjweHh4ePB48HgAAAEA
AAAAAlgDSAATAAATIREjFSMVIzUzNTM1MxEjNSE1M3gBaHh4eHh48Hj+IHgBaAFoeHh4eHj8uPDwAAEAAAAAAlgDSAATAAAzNSM1
MxUhESERIRUhFSEVMxEjFXh4eAFo/iACWP4gAWh4eHh4eAFoAWh4eHj+mHgAAQAAAAACWANIABcAADcjETM1MzUzFSMVIxUhFTMV
IxUhNSE1IXh4eHjw8HgBaHh4/pgBaP6YeAHgeHh4eHh48Hh48AABAAAAAAJYA0gADwAAMxEzNTM1IRUjNSERIxUjEfB4eP6YeAJY
eHgBaHjwePD+mHj+mAAAAQAAAAACWANIABsAADcjNTM1ITUhFSM1MzUhFTMVIxUzFSMVITUhNSF4eHgBaP6YeHgBaHh4eHj+mAFo
/ph48Hjw8PB4ePB48Hh48AAAAQAAAAACWANIABcAABMjNTM1IRUzESMVIxUjNTM1MzUhNSE1IXh4eAFoeHh48PB4/pgBaP6YAeDw
eHj+IHh4eHh4ePAAAAIA8AAAAWgCWAADAAcAABM1MxUDNTMV8Hh4eAHgeHj+IHh4AAIAeP+IAWgCWAADAAsAABM1MxUDNTM1MxUj
FfB48Hh4eAHgeHj9qHh4eHgAAQAAAAAB4ANIABsAACE1IzUjNSM1MzUzNTM1MxUjFSMVIxUzFTMVMxUBaHh4eHh4eHh4eHh4eHh4
eHh4eHh4eHh4eHh4eAAAAgAAAHgCWAJYAAMABwAAETUhFQE1IRUCWP2oAlgB4Hh4/ph4eAABAHgAAAJYA0gAGwAAMzUzNTM1MzUj
NSM1IzUzFTMVMxUzFSMVIxUjFXh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHgAAgAAAAACWANIABMAFwAANzUzNTM1IRUjNTM1
IRUzFSMVIxUHNTMV8Hh4/ph4eAFoeHh4eHjweHjweHh4ePB4ePB4eAABAAD/iAJYAtAAEwAAFzUjETM1IRUzESERMxUzESERIRV4
eHgBaHj+mHh4/pgB4Hh4Alh4eP4gAWjwAWj9qHgAAQAAAAACWANIAA8AABMhNSE1IRUzESMRIREjETN4AWj+mAFoeHj+mHh4Alh4
eHj9MAHg/iAC0AABAAAAAAJYA0gAEwAANyEVIREhFTMVIzUhFSEVMxEjESF4AWj+IAHgeHj+mAFoeHj+mHh4A0h4eHh4eP6YAWgA
AQAAAAACWANIABMAADM1IxEzNSEVMxUjNSERITUzFSMVeHh4AWh4eP6YAWh4eHgCWHh4eHj9qHh4eAAAAQAAAAACWANIAAsAADch
FSERIRUzESMRIXgBaP4gAeB4eP6YeHgDSHj9qAJYAAEAAAAAAlgDSAALAAAxESEVIRUzFSMRIRUCWP4g8PAB4ANIeHh4/ph4AAEA
AAAAAlgDSAAJAAAxESEVIRUzFSMRAlj+IPDwA0h4eHj+IAAAAQAAAAACWANIABEAADM1IxEzNSEVIREhESM1MxEjFXh4eAHg/iAB
aHjweHgCWHh4/agBaHj+IHgAAAEAAAAAAlgDSAALAAAxETMVITUzESMRIRF4AWh4eP6YA0jw8Py4AeD+IAAAAQB4AAAB4ANIAAsA
ADM1MxEjNSEVIxEzFXh4eAFoeHh4Alh4eP2oeAAAAQAAAAACWANIAAsAADM1IzUzFSERMxEjFXh4eAFoeHh4eHgC0P0weAAAAQAA
AAACWANIABcAADERMxUzNTM1MxUjFSMVMxUzESMRIzUjEXjweHh4eHh4eHjwA0jweHh4eHh4/pgBaHj+IAAAAQAAAAACWANIAAUA
ADERMxEhFXgB4ANI/TB4AAEAAAAAAlgDSAATAAAxETMVMxUzNTM1MxEjESMVIzUjEXh4eHh4eHh4eANIeHh4ePy4Alh4eP2oAAAB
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
eHh4AWh4eHh4eHj+mHh4eHgAAAEAAAAAAlgDSAAXAAAxNTM1IzUzNTM1MxUzFSM1IxUzFSMVIRV4eHh48Hh48PDwAWh48HjweHh4
ePB48HgAAQAAAAAC0AJYAB8AADcjFSM1MxEjNTMVMzUzFTM1MxUjETMVIzUjFSM1MxEj8Hh4eHh4ePB4eHh4eHjw8PB4eHgBaHh4
eHh4eP6YeHh4eAFoAAEAAAAAAlgDSAAjAAAzNSM1MzUjNTM1IzUjNTMVMxUzNTM1MxUjFSMVMxUjFTMVIxXw8PDw8Hh4eHh4eHh4
ePDw8PB4eHh4eHh4eHh4eHh4eHh4eHgAAgDwAAABaANIAAMABwAAExEzEQMRMxHweHh4AeABaP6Y/iABaP6YAAEAAAAAAlgDSAAf
AAATIzUzNSM1MzUhFSEVIRUzFSMVMxUjFSE1ITUhNSE1IXh4eHh4AeD+IAFoeHh4eP4gAeD+mAFo/pgBaHh4eHh4eHh4eHh4eHh4
eAACAAAC0AFoA0gAAwAHAAATNTMVITUzFfB4/ph4AtB4eHh4AAACAAAAAALQA0gABwAXAAA3ETMVIxUzFQUjETM1IRUzESMVITUh
ESHw8Hh4/ph4eAHgeHj+IAHg/iDwAWh4eHh4Alh4eP2oeHgCWAAAAgAAAHgB4ANIAAsADwAAEzUjNSE1IzUzFTMRBTUhFXh4AWjw
8Hj+IAHgAWh4eHh4eP6Y8Hh4AAACAAAAeALQAtAAEwAnAAAlNSM1IzUzNTM1MxUjFSMVMxUzFSE1IzUjNTM1MzUzFSMVIxUzFTMV
Alh4eHh4eHh4eHj+IHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eAAAAQAAAHgCWAHgAAUAACU1ITUhEQHg/iACWHjweP6Y
AAABAAAAAANIA0gAMwAANyM1MxEjESMRMzUzFTMVMxUzFTMRIxUjNSM1IzUhFSMVMzUzFTMRIxUjFSE1ITUjNSMVI/B4eHh4eHh4
eHh4eHh4eAFoeHh4eHh4/pgBaHh4eHh4AWj+mAFoeHh4eHgBaHh4eHh4eHh4/ph4eHh4eHgAAAEAAALQAlgDSAADAAARNSEVAlgC
0Hh4AAEAAAFoAeADSAAPAAATIzUzNTMVMxUjFSM1MzUjeHh48Hh48PDwAeDweHjweHjwAAIAAAAAAlgDSAALAA8AADc1IzUzNTMV
MxUjFQU1IRXw8PB48PD+mAJY8PB48PB48PB4eAABAAAA8AHgA0gAFwAAPQEzNTM1MzUjFSM1MzUzFTMVIxUjFTMVeHh48Hh48Hh4
ePDweHh4eHh4eHh4eHh4AAEAAADwAeADSAAbAAA3NSM1MxUzNSM1MzUjFSM1MzUzFTMVIxUzFSMVeHh48Hh48Hh48Hh4eHjweHh4
eHh4eHh4eHh4eHgAAAEAeAJYAWgDSAAHAAATNTM1MxUjFXh4eHgCWHh4eHgAAQAA/4gCWAJYAAsAABURMxEhETMRIxUhFXgBaHh4
/ph4AtD+IAHg/iB4eAABAAAAAALQA0gAEQAAMxEjNSM1MzUzNSEVIxEjESMR8Hh4eHgB4Hh4eAFoeHh4eHj9MALQ/TAAAAEA8AFo
AWgB4AADAAATNTMV8HgBaHh4AAEAAP+IAWgA8AALAAAVNTM1IzUzFTMVIxXweHh4eHh4eHh4eHgAAQAAAPABaANIAAsAAD0BMzUj
NTM1MxEzFXh4eHh48HjweHj+IHgAAAIAAAB4AeADSAAPABMAABMjNTM1MxUzFSMVIzUzNSMDNSEVeHh48Hh48PDweAHgAeDweHjw
eHjw/ah4eAAAAgAAAHgC0ALQABMAJwAAJTUzNTM1IzUjNTMVMxUzFSMVIxUhNTM1MzUjNSM1MxUzFTMVIxUjFQFoeHh4eHh4eHh4
/iB4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHgAAAEAAAAAA0gDSAAnAAAlMzUjNSMVIxUjFSM1MzUjNSM1MzUzETM1MzUz
NTMVIxUzESM1IzUzAlh4eHh4eHh4eHh4eHh4eHh48HjwePB4eHjweHjw8Hh4/iB48Hh48P4gePAAAQAAAAADSANIACcAADM1MzUj
NSM1MzUzETM1MzUzNTMVIxUzFSMVMxUjNTM1IzUjFSMVIxV4eHh4eHh4eHh4ePB4ePB4eHh4eHjw8Hh4/iB48Hh48PB4ePB4eHjw
eAAAAQAAAAADSANIAC8AACUzNSM1IxUjFSMVIzUzNTM1IxUjNTM1IzUjNSEVIxUzFTM1MzUzFSMVMxEjNSM1MwJYeHh4eHh4eHh4
8PB4eAFoeHh4eHh48HjwePB4eHjweHjweHh4eHh4eHh48Hh48P4gePAAAgAA/4gCWALQAAMAFwAAEzUzFQM1IzUzNTM1MxUjFSMV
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
IxUDNSMRMxEhETMReHh4eHh4eHh4AWh4AtB4eHh4eHj9MHgB4P4gAeD9qAAAAwAAAAACWANIAAMABwARAAABNTMVITUzFQM1IxEz
ESERMxEBaHj+mHh4eHgBaHgC0Hh4eHj9MHgB4P4gAeD9qAAAAgAA/4gCWAPAAAcAFwAAEzUzNTMVIxUBNSE1ITUjETMRIREzESMV
8Hh4eP6YAeD+mHh4AWh4eALQeHh4ePy4eHh4AWj+mAFo/ah4AAEAAP+IAlgDSAAPAAA3IRUhFSMRMxUhFTMVIzUheAFo/ph4eAFo
eHj+mPB48APA8Hjw8AADAAD/iAJYA0gAAwAHABcAAAE1MxUhNTMVAzUhNSE1IxEzESERMxEjFQFoeP6YePAB4P6YeHgBaHh4AtB4
eHh4/Lh4eHgBaP6YAWj9qHgAAAEAAAFoAtAB4AADAAARNSEVAtABaHh4AAEAAAFoA8AB4AADAAARNSEVA8ABaHh4AAMAAAAAA0gA
eAADAAcACwAAITUzFSE1MxUhNTMVAtB4/iB4/iB4eHh4eHh4AAABAAAAeAJYAtAAEwAANzUzNSE1ITUjNTMVMxUzFSMVIxXweP6Y
AWh4eHh4eHh4eHh4eHh4eHh4eAAAAQAAAHgB4AJYAAsAADc1IzUzNTMVMxUjFXh4ePB4eHh48Hh48HgAAAAAAQAAAMQB9AAJAAAA
AAABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAASACQATgBzAJsAywDXAPQBEAEsAUABTwFbAWYBgQGpAb0B4QIGAiQCQwJlAn8CpgLJ
AtsC8QMVAygDSwNtA40DqQPJA+cD/gQTBCYEQwRZBG4EgwSkBLIEzwTsBQcFIAVCBWAFgwWUBaoFxwXkBhEGLQZNBl4GegaLBqcG
swbDBuAG/QcbBzcHVQdtB4oHowe8B9kH+QgMCCcIOwhWCHMIkAioCMUI3gjyCQ8JJglRCWwJiAmkCbAJywnmCeYJ+QofCj4KZwqS
CqYK0grkCwoLJgtYC2gLqAu0C8wL5gwFDCkMOQxPDGsMdwyKDJ4MvQzvDSANUA2JDawN0g34DiIOUA54DqQOxQ7pDwoPKw9QD3MP
kw+zD9cP+RAYEEkQbxCVEL8Q7REVEUARYxGEEaURyhHtEhQSLxJREnkSoRLNEv0TJxNXE30ToRPJE/EUHRRHFGQUgRSiFMEU6xUS
FTgVXhWIFbYV3hX3FhkWOBZXFnoWmxbBFtsXAxcPFxsXMhdPF2MAAAABAAAABDMz+6Q69l8PPPUACwQ4AAAAAOVYqdYAAAAA5Vip
3wAA/xBaAASwAAAACAACAAAAAAAAAtAAJAAAAPAAeAAAAAAAAAAAAPAAeAB4AHgAAAB4AAAA8AAAAAAAAAAAAAAAAAAAAAAAAAAA
AAAA8AB4AAAAAAB4AAAAAAAAAAAAAAAAAAAAAAAAAAAAeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeAAAAHgA
AAAAAHgAAAAAAAAAAAAAADwAAAAAADwAAAA8ADwAAAAAAAAAAAAAAAAAAAA8AAAAAAAAAAAAAAAAAAAA8AB4AAAAAADwAAAAAAAA
AAAA8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB4AAAAAADwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
AAB4AHgAeAB4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPAA8ADwAPAAA
AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEAAASw/xAAYQLQAACo0FoAAAEAAAAAAAAAAAAAAAAA
AAABAAQC0AGQAAUAAAK+AvQAAACXAr4C9AAAAgYANQEXAAACAAYJAAAAAAAAgAAAAwAAICAAAAAAAAAAAAAAAAAAwAAgJc8DwP+I
AGEEsADwAAAAAQAAAAACWANIAAAAIAAgAAAAAgAAAAMAAAAUAAMAAQAAABQABABQAAAAEAAQAAMAAAB+AKwA/yAUICYhkiXP//8A
AAAgAKAAriATICYhkiXP////4f/A/7/grOCb3zDa9AABAAAAAAAAAAAAAAAAAAAAAAAAAAcAWgADAAEECQAAAGoAAAADAAEECQAB
ABIAagADAAEECQACAA4AfAADAAEECQADAEoAigADAAEECQAEABIAagADAAEECQAFABYA1AADAAEECQAGABIAagBJAGQAcgBlAGUA
cwAgAEgAYQBzAHMAYQBuACwAIABoAHQAdABwAHMAOgAvAC8AZwBpAHQAaAB1AGIALgBjAG8AbQAvAEkAZAByAGUAZQBzAEkAbgBj
AC8ATQBvAG4AbwBjAHIAYQBmAHQATQBvAG4AbwBjAHIAYQBmAHQAUgBlAGcAdQBsAGEAcgBGAG8AbgB0AEYAbwByAGcAZQAgADIA
LgAwACAAOgAgAE0AbwBuAG8AYwByAGEAZgB0ACAAOgAgADUALQAxADIALQAyADAAMgA1AFYAZQByAHMAaQBvAG4AIAA0AC4AMgAD
AAAAAAAA/6EAMgAAAAEAAAAAAAAAAAAAAAAAAAAAAAAAAf//AAIAAQAAAAwAAAAAAAAAAgABAAEAwwABAAAAAQAAAAoADAAOAAAA
AAAAAAEAAAAKABwAHgACZGZsdAAObGF0bgAOAAAAAAAAAAA=
"""

# Bloques de 16x16 que se repiten: piedra en los paneles y tierra en el fondo.
STONE_PNG = (
    "iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAIAAACQkWg2AAAC0ElEQVR4nCXQTU/aYADA8T5PH0pJK1CKT9t5YMCi"
    "GBO9+ELQRBJ8STz6kfwIy77Esmm2eAB30YNZ1ICGUJoWqEgmTWFTRl0s5EnbHbz9b//kB46OjobDISFkd3cXIdTp"
    "dPr9X4VCYTwe//79ZNvWcDjk+agoiisrKwzDIFnGjuMUi0UAgGma3W63WCy2Wnoul3t9nbx/n5lOCUVRy8vLnU4H"
    "Qgjv7u7W1taazaamaZPJ5Pn5OQgCjLGmaW/tOA5N0xcXF4qiMAwDPc+rVCqZTAYh9PLy8vaxLFsQRJqmr6+vIYTb"
    "29s8z9dqtdvbW/Dp08dEInl6ekrTtO/7oVAoEgmnUulGo0HT9P7+PiHEsiwAQK/XwzgJvn07qdXuCCEbGxuO40Sj"
    "0R8/Kv/+vQqCcHh4aJpmv99PJBJPT0/RaLTbNWGj0Xz3Tnacv6PRaDQa6bquKHMzMzOe552cfB2PRxgnp1NXkqR2"
    "uz2ZTBBF+bY9VJS5y8tL13UhhAih9fX12dlZ0zQNow0AEITYzU2V53me59FgMNjZ2fN9P5fLmaZ5f39/cHAwGAwg"
    "hNlsNhaLtVqtpaUlRZlrNpuEEBQEQaPRCIfDhBCMcb1eL5fLHMcVCoU3MYzx9++noiiWSiUAAPzz57nX60EIKYo6"
    "OzuLx+MAgCAIjo+PDcNQFEXTNIzx1tYWwzCGYSCO41iWrVarQRBIkpTP52OxmK7r4XC4Xq9LkhSPx0ulkqqqgiAE"
    "QYBYll1dXfU8z/PIz59Xtm2HQiGO4zKZTD6fr1QqNE0TQhBC4/FY1zXw5ctnhmEfHh48z3t8fJxOp7Ztp9NphBDG"
    "2HXdfr8vy3IikXhDR+fn5x8+zCuK0m63GYZJJpPpdNowDIqiLMtaXFykKMp13aurqyAIRFFE8/O5avUmlUrFYkIk"
    "ElFVlWXZvb0dVVV9n9I0LZvNLiwsbG5ulstlWZb/AxeGdXksPWuuAAAAAElFTkSuQmCC"
)
DIRT_PNG = (
    "iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAIAAACQkWg2AAAC0klEQVR4nAXBXU/bVhgA4Pc957QFtQkEByfBmFBU"
    "QROSjhYKhFE0qeqkStVoezNp9/sDk3rRf9FfUfWmP2HTPpDGYN1YV2AsJST+ip0YO3YCVRL7nD4Pvn7xpG4HEBO3"
    "dyE4r9yZOzVahF2x2x1EtFwvJ0kC+drtqT+OzEpJJb+8t/rDaPekAQBIiHZ+Ociv7hzUhnG0Vpi5t5BHCpOpkZrl"
    "m97Fm5+O8O3LZz/+o12jYHnd7criu6oBQkRxvFqa2z/WGAIAaK0wFvzbr5Z2D0+J3gpQvbtRVKfSSeO8ozldQaBS"
    "vmm1/dxEIhZxTk6ocnJ7Y6FqODEQAgCisd9oBQ++uPVX1VopKhTpQdW6QumfhzURYYPdBIBm2/v7RI+GnJ3ZQac7"
    "iLPiVLMzUoqBaDgeQ2K2OnlFxpjr//6WSyWcIFKzE+ulWbJ1Z0aSRptuaLphdvlryw2mJsaebJQfV4pCiPvlmWcP"
    "ygBMydxARMP12e6xMQpkuZynBE4//qxmxs12uP9/fTI10rA705nUIBIghlrTnZUlLhjJZpIRsP3/NN3xba/bjwkX"
    "YHtdz++vFqcHA+60PUopo6N71aZuu0xvhtOTyb1jTXAQAvaONAEwlx0jiNZ5iJwDXl0p5Bilv3/gufQ4ARH1+0M1"
    "ndxcmltZmFbk5HcPF6XrRLM760V18+48paJm+nWzJd977Hghvvr+ke54AmhWSiDSvJzYPawrk4k6UfPoYByZbqg5"
    "wfKtnOVf2n4Hf/hmpdn5tDqfqTf92VwKQSiZiZ2DOiEEgQMljAtOMeaiMp/nJCI8EpuFrNkOkRLT7ZnehWX76bFR"
    "QFpzwo3bSsPtIeJ6QdHdttbqkYx846MR6G7wZSnPRXxmuWeti/cNe6049Xxr8dcP+v2CIji8OzEFGyEMGQEERp5u"
    "luqOp0hjg5ikl7aun+zY58GQx4xQw/FVeRwRjbZvur3PWAmCpVzFbUsAAAAASUVORK5CYII="
)


def set_theme() -> None:
    set_language(load_language())
    if sys.platform == "win32":
        ctk.deactivate_automatic_dpi_awareness()  # que Windows escale todo por igual
    setup_font()
    ctk.set_appearance_mode("dark")
    ctk.set_default_color_theme("green")
    for widget in ("CTkButton", "CTkEntry", "CTkSegmentedButton", "CTkCheckBox", "CTkFrame"):
        ctk.ThemeManager.theme[widget]["corner_radius"] = 0  # esquinas rectas, como bloques


def main() -> None:
    if sys.argv[1:2] == ["--make-update"]:
        print(f"Creado: {make_update(' '.join(sys.argv[2:]))}")
        return
    if run_installed_update():
        return
    set_theme()
    app = App()
    app.after(500, confirm_start)
    app.after(2000, lambda: app.look_for_update(quiet=True))
    app.mainloop()
    confirm_start()


if __name__ == "__main__":
    main()
