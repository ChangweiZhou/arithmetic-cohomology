# Original kernel cohomology linearity and finiteness step

The actual base-ring actions on the original kernel short exact sequence now produce an exact five-arrow R-linear cohomology sequence. The connecting map is linear by the checked naturality of the actual Ext extension class. Forgetting the scalar structure recovers the original derived-functor sequence.

The original finite-module exact-sequence lemma and dimension-shift step are checked too. The latter deduces finiteness of the middle cohomology term from the adjacent terms in the actual kernel sequence; it does not assume a desired finite resolution or conclude arithmetic cohomology finiteness by itself.

Validation: the pure module lemma passed in session 46136. The exact linear-sequence core, dimension-shift core and ordinary six-report audit passed in session 83748 on October 13, 2026. All audit reports use only propext, Classical.choice and Quot.sound. The mathematical declaration bodies are unchanged. Imports were narrowed to the accepted cores, including the direct import of the checked Ext/Čech naturality source. External limits remained 180 seconds, 6500 MiB and one thread.

The three import-preserving compatibility facades are published atomically and remain uncompiled. This is a narrow source-bound acceptance, not a full-branch build. Actual arithmetic H0/H1 finiteness and the remaining geometric finite-model/trace attachments remain separate.
