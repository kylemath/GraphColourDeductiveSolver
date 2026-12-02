# Shared-engine change log (edits made by the coordinating session, not by any mission agent)

- 2026-11-27 15:45:50  collab_s5engine.c (CLI text reader only): range-check vertex ids before narrowing to a byte; reject n < 4, odd n,
  truncated records.  No change to the library API, to struct layouts or to any classification result.
  collab_s5.py: PCG.__init__ now validates simplicity/symmetry (raises ValueError instead of assuming).
  Reason: external code review of the other session's c_exhaustive_step5.c; the same hazards were checked here.
