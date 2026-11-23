# Lean 4 & LeanBlueprint Setup Guide (Windows)

This guide records the local setup and troubleshooting steps required to link `erdos-basic`, compile `doc-gen4` API documentation, and serve the `leanblueprint` site on Windows 11 / PowerShell.

---

## 1. Linking Local `erdos-basic` Dependency

Because this repo depends on `math-lean-erdos-basic`, you can point `.lake\packages\erdos-basic` to a local checkout via a Windows junction:

```powershell
# 1. Ensure the directory exists
New-Item -ItemType Directory -Force -Path .lake\packages | Out-Null

# 2. Remove any cached git clone of erdos-basic
Remove-Item -Recurse -Force .lake\packages\erdos-basic -ErrorAction SilentlyContinue

# 3. Create a junction pointing to your local basic project
New-Item -ItemType Junction -Path .lake\packages\erdos-basic -Target ..\erdos-basic
```

### Standard Local Workflow

```powershell
lake build
leanblueprint pdf      # run before `web` so bibliography resolves cleanly
leanblueprint web
lake exe checkdecls blueprint/lean_decls
leanblueprint serve    # serves on http://localhost:8000
```

---

## 2. Building `doc-gen4` Alongside `leanblueprint` (Windows)

* **Objective:** Serve `leanblueprint` alongside full Lean 4 API docs (`doc-gen4`) so declaration badges and `find/#doc/...` links resolve without 404 errors.
* **Key Dependencies:** `doc-gen4` (uses `leansqlite` C bindings), `leanblueprint` (LaTeX + PlasTeX).

### Step 1: Install MSYS2 UCRT64 GCC

In the **MSYS2 UCRT64** terminal:

```bash
pacman -S --needed mingw-w64-ucrt-x86_64-gcc
```

*(Provides `gcc.exe` and `cc.exe` with a self-contained C standard library; `leansqlite` invokes `cc` directly and fails if Clang resource headers are mixed into `C_INCLUDE_PATH`.)*

### Step 2: Configure PowerShell Environment

```powershell
$env:C_INCLUDE_PATH = ""
$env:PATH = "C:\msys64\ucrt64\bin;$env:PATH"
cc --version
```

### Step 3: Build Docs and Copy Into Blueprint Output

```powershell
lake clean
lake build :docs

New-Item -ItemType Directory -Force -Path ".lake\build\blueprint\docs"
Copy-Item -Recurse -Force ".lake\build\doc\*" ".lake\build\blueprint\docs\"
```

---

## 3. Troubleshooting Reference

| Issue | Root Cause | Resolution |
| :--- | :--- | :--- |
| `Undefined control sequence: \lean` in LaTeX Workshop | Standard TeX engines lack PlasTeX blueprint macros | Added `\providecommand` fallbacks in `blueprint/src/blueprint.sty`, `\usepackage{blueprint}` in `print.tex`, and `%! TEX root = print.tex` in content files. |
| `Missing $ inserted` in `itemize` | `\Cref` without `cleveref`, or non-breaking spaces (`U+00A0`) | Use standard `\ref` and plain ASCII spaces. |
| 404 on `/docs/find/#doc/...` | `doc-gen4` HTML not copied into blueprint web tree | Run `lake build :docs` and copy `.lake/build/doc/*` into `.lake/build/blueprint/docs/`. |
| `failed to execute 'cc'` / `stdbool.h not found` | No `cc.exe` on Windows `PATH`, or mixed Clang/GCC headers | Install MSYS2 UCRT64 GCC, clear `$env:C_INCLUDE_PATH`, and prepend `C:\msys64\ucrt64\bin` to `$env:PATH`. |
| Missing bibliography in web build | PlasTeX expects `.bbl` generated first | Run `leanblueprint pdf` before `leanblueprint web`. |
