make DC=dmd "DFLAGS=-g -debug"
if ($LASTEXITCODE -eq 0) { ./psi @args }
