#!/bin/sh
# Build both sessions from this folder (needs only an Isabelle2025-2 installation).
isabelle build -v -d PCIR_Proofs -d PCIR_Quotient PCIR_Quotient 2>&1 | tee build_log.txt
echo "---- errors ----"
grep -n -A12 "\*\*\*" build_log.txt | head -200
