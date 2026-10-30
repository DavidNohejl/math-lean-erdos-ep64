## EP64
Erdos problem 64 - Erdos-Gyrfas conjecture.

Does every finite graph with minimum degree at least 3 contain a cycle of length $2^𝑘$ for some $𝑘 ≥2$?

## Repository structure

.
├── readme.md
├── blueprint               # leanblueprint
├── calculations            # computational scripts
│   └── grow_root.cpp       # exhaustive search for counterexample to E
├── DavidNohejl             # Lean formalizations
│   └── Erdos
│       ├── EP64 
│       │   ├── Basic.lean
│       │   └── EP64.lean
│       │   └── ...
│       └── EP64.lean       # Main Erdos-Gyarfas conjecture


## Running locally 
Because this repo depends on math-lean-erdos-basic git repo, this is workaround to use local folder instead

# 1. Ensure the directory exists
New-Item -ItemType Directory -Force -Path .lake\packages | Out-Null

# 2. Remove any cached git clone of erdos-basic
Remove-Item -Recurse -Force .lake\packages\erdos-basic -ErrorAction SilentlyContinue

# 3. Create a junction pointing to your local basic project
New-Item -ItemType Junction -Path .lake\packages\erdos-basic -Target ..\erdos-basic


lake env leanblueprint

Then workflow is
lake build
leanblueprint web
lake exe checkdecls blueprint/lean_decls
leanblueprint serve -> localhost:8000

Here is a step-by-step summary of the issues encountered, root causes, and resolutions to save for your project's developer documentation.

---

# Lean 4 & LeanBlueprint Documentation Setup Guide (Windows)

This document records the troubleshooting and setup required to compile `doc-gen4` documentation and host it alongside `leanblueprint` on Windows.

---

## 1. Context & Architecture

* **Objective:** Serve a `leanblueprint` website alongside full Lean 4 API documentation (`doc-gen4`) so that declaration badges and `find/#doc/...` links resolve without 404 errors.
* **Platform:** Windows 11 / PowerShell
* **Key Dependencies:**
* `doc-gen4` (relies on `leansqlite` and C native bindings)
* `leanblueprint` (LaTeX + PlasTeX)
* Toolchain: `leanprover/lean4:v4.35.0-rc3`



---

## 2. Issues Encountered & Resolutions

### Issue 1: Missing Blueprint Macros (`\lean`, `\uses`, etc.)

* **Symptom:** VS Code LaTeX Workshop reported `Undefined control sequence: \lean` and failed to compile `print.tex`.
* **Root Cause:** Neither `macros/common.tex` nor `blueprint.sty` had fallback definitions for Plastex blueprint macros when running standard TeX engines.
* **Resolution:**
1. Updated `blueprint.sty` to include fallback macros:
```latex
\providecommand{\lean}[1]{}
\providecommand{\leanok}{}
\providecommand{\uses}[1]{}
\providecommand{\proves}[1]{}

```


2. Added `\usepackage{blueprint}` to `print.tex`.
3. Added `%! TEX root = print.tex` at the top of content files so LaTeX Workshop knows which file to build.



---

### Issue 2: `Missing $ inserted` in `\begin{itemize}`

* **Symptom:** TeX threw `Missing $ inserted` inside an `itemize` list.
* **Root Causes:**
1. Use of `\Cref{...}` without the `cleveref` package loaded in LaTeX.
2. Hidden non-breaking spaces (Unicode `U+00A0`) copied into the LaTeX file from web text.


* **Resolution:**
1. Replaced `\Cref` with standard `\ref`.
2. Replaced indentation with clean standard ASCII spaces.



---

### Issue 3: Dead Links (`404 Not Found`) on `#doc/...` URLs

* **Symptom:** Blueprint links like `.../docs/find/#doc/DavidNohejl.Erdos.EP64...` resulted in 404s.
* **Root Cause:** `leanblueprint` links point to the `doc-gen4` output structure, but `doc-gen4` had not yet been compiled and copied into the blueprint web tree.
* **Resolution:** Needed to build documentation with `lake build :docs` and place the output in the blueprint's `docs/` subdirectory.

---

### Issue 4: `error: failed to execute 'cc': the system cannot find the file specified`

* **Symptom:** Running `lake build :docs` crashed immediately while compiling `leansqlite.c`.
* **Root Cause:** Windows has no native `cc.exe`. The build script in `leansqlite` hardcodes `cc` rather than reading `$env:CC`.
* **Attempted Fix:** Pointing to Lean's bundled LLVM toolchain failed because `leansqlite` expected `cc` as an exact executable on `PATH`.

---

### Issue 5: `stdbool.h not found` and `missing binary operator`

* **Symptom 1:** Running raw `clang.exe` resulted in `stdbool.h: file not found` because Clang's internal resource headers were not on the include path.
* **Symptom 2:** Setting `$env:C_INCLUDE_PATH` to Clang headers and trying to compile with GCC resulted in:
`missing binary operator before token '('` inside `__stddef_offsetof.h` due to GCC encountering Clang-specific preprocessor macros.
* **Root Cause:** Mixed compiler headers (Clang headers passed to GCC).

---

## 3. Working Solution (Reproducible Setup)

To build `doc-gen4` cleanly on Windows with `leansqlite`:

### Step 1: Install MSYS2 UCRT64 GCC

1. Open the **MSYS2 UCRT64** terminal.
2. Install the UCRT64 GCC toolchain:
```bash
pacman -S --needed mingw-w64-ucrt-x86_64-gcc

```


*(This provides `gcc.exe` and `cc.exe` with a self-contained C standard library).*

### Step 2: Configure PowerShell Environment

In your repository's PowerShell session, ensure:

1. `C_INCLUDE_PATH` is empty (so it does not leak conflicting Clang headers).
2. MSYS2 UCRT64 `bin` is at the very front of `$env:PATH`:

```powershell
# Reset include path
$env:C_INCLUDE_PATH = ""

# Prepend UCRT64 toolchain
$env:PATH = "C:\msys64\ucrt64\bin;$env:PATH"

# Verify cc points to GCC
cc --version

```

### Step 3: Clean and Build Documentation

```powershell
lake clean
lake build :docs

```

### Step 4: Link Documentation to Blueprint Web Output

Once `lake build :docs` finishes:

```powershell
# Create destination directory
New-Item -ItemType Directory -Force -Path ".lake\build\blueprint\docs"

# Copy generated doc-gen HTML into blueprint web directory
Copy-Item -Recurse -Force ".lake\build\doc\*" ".lake\build\blueprint\docs\"

```

Deploying `.lake/build/blueprint/` will ensure all blueprint nodes and declaration links resolve properly.

There is known issue with bibliografy - has to do leanblueprint pdf before leanblueprint web