$ErrorActionPreference = "Stop"

Write-Host "Lean version:"
lean --version
if ($LASTEXITCODE -ne 0) { throw "lean --version failed" }

Write-Host "`nUpdating pinned dependencies..."
lake update
if ($LASTEXITCODE -ne 0) { throw "lake update failed" }

Write-Host "`nFetching Mathlib cache..."
lake exe cache get
if ($LASTEXITCODE -ne 0) { throw "lake exe cache get failed" }

Write-Host "`nBuilding all CLS modules..."
lake build
if ($LASTEXITCODE -ne 0) { throw "lake build failed" }

Write-Host "`nBuild finished. Review #print axioms output for the main theorem."
