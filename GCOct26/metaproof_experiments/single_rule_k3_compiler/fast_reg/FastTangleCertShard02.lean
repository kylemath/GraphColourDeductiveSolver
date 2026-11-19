import FastTangleData586

/-! # FastTangleCertShard02: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard02 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkWheelDCert cf_11
          else
            if i < 2 then
              checkLinearDCert dict74Exec word_30 cf_30
            else
              checkLinearCFCert dict74Exec word_35 ms_35 cf_35 eqR_35 eqI_35 lbl_35
        else
          if i < 4 then
            checkLinearDCert dict74Exec word_52 cf_52
          else
            if i < 5 then
              checkLinearCFCert dict74Exec word_57 ms_57 cf_57 eqR_57 eqI_57 lbl_57
            else
              checkLinearDCert dict74Exec word_85 cf_85
      else
        if i < 9 then
          if i < 7 then
            checkLinearDCert dict74Exec word_86 cf_86
          else
            if i < 8 then
              checkLinearDCert dict74Exec word_96 cf_96
            else
              checkLinearCFCert dict74Exec word_100 ms_100 cf_100 eqR_100 eqI_100 lbl_100
        else
          if i < 10 then
            checkLinearCFCert dict74Exec word_125 ms_125 cf_125 eqR_125 eqI_125 lbl_125
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_144 ms_144 cf_144 eqR_144 eqI_144 lbl_144
            else
              checkLinearDCert dict74Exec word_149 cf_149
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearCFCert dict74Exec word_179 ms_179 cf_179 eqR_179 eqI_179 lbl_179
          else
            if i < 14 then
              checkLinearCFCert dict74Exec word_185 ms_185 cf_185 eqR_185 eqI_185 lbl_185
            else
              checkLinearDCert dict74Exec word_201 cf_201
        else
          if i < 16 then
            checkLinearCMCert dict74Exec word_202 ms_202 cf_202 eqR_202 eqI_202 lbl_202
          else
            if i < 17 then
              checkLinearCFCert dict74Exec word_209 ms_209 cf_209 eqR_209 eqI_209 lbl_209
            else
              checkLinearCFCert dict74Exec word_236 ms_236 cf_236 eqR_236 eqI_236 lbl_236
      else
        if i < 21 then
          if i < 19 then
            checkLinearCFCert dict74Exec word_245 ms_245 cf_245 eqR_245 eqI_245 lbl_245
          else
            if i < 20 then
              checkLinearCFCert dict74Exec word_248 ms_248 cf_248 eqR_248 eqI_248 lbl_248
            else
              checkLinearCFCert dict74Exec word_257 ms_257 cf_257 eqR_257 eqI_257 lbl_257
        else
          if i < 22 then
            checkLinearDCert dict74Exec word_273 cf_273
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_276 ms_276 cf_276 eqR_276 eqI_276 lbl_276
            else
              checkLinearCFCert dict74Exec word_299 ms_299 cf_299 eqR_299 eqI_299 lbl_299
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_306 ms_306 cf_306 eqR_306 eqI_306 lbl_306
          else
            if i < 26 then
              checkLinearDCert dict74Exec word_323 cf_323
            else
              checkLinearCFCert dict74Exec word_367 ms_367 cf_367 eqR_367 eqI_367 lbl_367
        else
          if i < 28 then
            checkLinearCFCert dict74Exec word_368 ms_368 cf_368 eqR_368 eqI_368 lbl_368
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_373 ms_373 cf_373 eqR_373 eqI_373 lbl_373
            else
              checkLinearDCert dict74Exec word_382 cf_382
      else
        if i < 33 then
          if i < 31 then
            checkLinearDCert dict74Exec word_416 cf_416
          else
            if i < 32 then
              checkLinearDCert dict74Exec word_421 cf_421
            else
              checkLinearDCert dict74Exec word_423 cf_423
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_445 ms_445 cf_445 eqR_445 eqI_445 lbl_445
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_453 ms_453 cf_453 eqR_453 eqI_453 lbl_453
            else
              checkLinearCFCert dict74Exec word_476 ms_476 cf_476 eqR_476 eqI_476 lbl_476
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearDCert dict74Exec word_481 cf_481
          else
            if i < 38 then
              checkLinearDCert dict74Exec word_482 cf_482
            else
              checkLinearDCert dict74Exec word_486 cf_486
        else
          if i < 40 then
            checkLinearDCert dict74Exec word_494 cf_494
          else
            if i < 41 then
              checkLinearDCert dict74Exec word_522 cf_522
            else
              checkLinearCFCert dict74Exec word_533 ms_533 cf_533 eqR_533 eqI_533 lbl_533
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_543 ms_543 cf_543 eqR_543 eqI_543 lbl_543
          else
            if i < 44 then
              checkLinearCFCert dict74Exec word_550 ms_550 cf_550 eqR_550 eqI_550 lbl_550
            else
              checkLinearCMCert dict74Exec word_583 ms_583 cf_583 eqR_583 eqI_583 lbl_583
        else
          if i < 47 then
            if i < 46 then
              checkLinearCFCert dict74Exec word_598 ms_598 cf_598 eqR_598 eqI_598 lbl_598
            else
              checkLinearCFCert dict74Exec word_616 ms_616 cf_616 eqR_616 eqI_616 lbl_616
          else
            if i < 48 then
              checkLinearCFCert dict74Exec word_622 ms_622 cf_622 eqR_622 eqI_622 lbl_622
            else
              checkLinearDCert dict74Exec word_631 cf_631

theorem shard02_all_ok : (List.range 49).all checkShard02 = true := by
  native_decide

theorem cert_11 : checkWheelDCert cf_11 = true :=
  (List.all_eq_true.mp shard02_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_30 : checkLinearDCert dict74Exec word_30 cf_30 = true :=
  (List.all_eq_true.mp shard02_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_35 : checkLinearCFCert dict74Exec word_35 ms_35 cf_35 eqR_35 eqI_35 lbl_35 = true :=
  (List.all_eq_true.mp shard02_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_52 : checkLinearDCert dict74Exec word_52 cf_52 = true :=
  (List.all_eq_true.mp shard02_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_57 : checkLinearCFCert dict74Exec word_57 ms_57 cf_57 eqR_57 eqI_57 lbl_57 = true :=
  (List.all_eq_true.mp shard02_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_85 : checkLinearDCert dict74Exec word_85 cf_85 = true :=
  (List.all_eq_true.mp shard02_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_86 : checkLinearDCert dict74Exec word_86 cf_86 = true :=
  (List.all_eq_true.mp shard02_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_96 : checkLinearDCert dict74Exec word_96 cf_96 = true :=
  (List.all_eq_true.mp shard02_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_100 : checkLinearCFCert dict74Exec word_100 ms_100 cf_100 eqR_100 eqI_100 lbl_100 = true :=
  (List.all_eq_true.mp shard02_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_125 : checkLinearCFCert dict74Exec word_125 ms_125 cf_125 eqR_125 eqI_125 lbl_125 = true :=
  (List.all_eq_true.mp shard02_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_144 : checkLinearCFCert dict74Exec word_144 ms_144 cf_144 eqR_144 eqI_144 lbl_144 = true :=
  (List.all_eq_true.mp shard02_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_149 : checkLinearDCert dict74Exec word_149 cf_149 = true :=
  (List.all_eq_true.mp shard02_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_179 : checkLinearCFCert dict74Exec word_179 ms_179 cf_179 eqR_179 eqI_179 lbl_179 = true :=
  (List.all_eq_true.mp shard02_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_185 : checkLinearCFCert dict74Exec word_185 ms_185 cf_185 eqR_185 eqI_185 lbl_185 = true :=
  (List.all_eq_true.mp shard02_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_201 : checkLinearDCert dict74Exec word_201 cf_201 = true :=
  (List.all_eq_true.mp shard02_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_202 : checkLinearCMCert dict74Exec word_202 ms_202 cf_202 eqR_202 eqI_202 lbl_202 = true :=
  (List.all_eq_true.mp shard02_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_209 : checkLinearCFCert dict74Exec word_209 ms_209 cf_209 eqR_209 eqI_209 lbl_209 = true :=
  (List.all_eq_true.mp shard02_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_236 : checkLinearCFCert dict74Exec word_236 ms_236 cf_236 eqR_236 eqI_236 lbl_236 = true :=
  (List.all_eq_true.mp shard02_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_245 : checkLinearCFCert dict74Exec word_245 ms_245 cf_245 eqR_245 eqI_245 lbl_245 = true :=
  (List.all_eq_true.mp shard02_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_248 : checkLinearCFCert dict74Exec word_248 ms_248 cf_248 eqR_248 eqI_248 lbl_248 = true :=
  (List.all_eq_true.mp shard02_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_257 : checkLinearCFCert dict74Exec word_257 ms_257 cf_257 eqR_257 eqI_257 lbl_257 = true :=
  (List.all_eq_true.mp shard02_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_273 : checkLinearDCert dict74Exec word_273 cf_273 = true :=
  (List.all_eq_true.mp shard02_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_276 : checkLinearCFCert dict74Exec word_276 ms_276 cf_276 eqR_276 eqI_276 lbl_276 = true :=
  (List.all_eq_true.mp shard02_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_299 : checkLinearCFCert dict74Exec word_299 ms_299 cf_299 eqR_299 eqI_299 lbl_299 = true :=
  (List.all_eq_true.mp shard02_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_306 : checkLinearCFCert dict74Exec word_306 ms_306 cf_306 eqR_306 eqI_306 lbl_306 = true :=
  (List.all_eq_true.mp shard02_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_323 : checkLinearDCert dict74Exec word_323 cf_323 = true :=
  (List.all_eq_true.mp shard02_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_367 : checkLinearCFCert dict74Exec word_367 ms_367 cf_367 eqR_367 eqI_367 lbl_367 = true :=
  (List.all_eq_true.mp shard02_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_368 : checkLinearCFCert dict74Exec word_368 ms_368 cf_368 eqR_368 eqI_368 lbl_368 = true :=
  (List.all_eq_true.mp shard02_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_373 : checkLinearCFCert dict74Exec word_373 ms_373 cf_373 eqR_373 eqI_373 lbl_373 = true :=
  (List.all_eq_true.mp shard02_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_382 : checkLinearDCert dict74Exec word_382 cf_382 = true :=
  (List.all_eq_true.mp shard02_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_416 : checkLinearDCert dict74Exec word_416 cf_416 = true :=
  (List.all_eq_true.mp shard02_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_421 : checkLinearDCert dict74Exec word_421 cf_421 = true :=
  (List.all_eq_true.mp shard02_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_423 : checkLinearDCert dict74Exec word_423 cf_423 = true :=
  (List.all_eq_true.mp shard02_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_445 : checkLinearCFCert dict74Exec word_445 ms_445 cf_445 eqR_445 eqI_445 lbl_445 = true :=
  (List.all_eq_true.mp shard02_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_453 : checkLinearCFCert dict74Exec word_453 ms_453 cf_453 eqR_453 eqI_453 lbl_453 = true :=
  (List.all_eq_true.mp shard02_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_476 : checkLinearCFCert dict74Exec word_476 ms_476 cf_476 eqR_476 eqI_476 lbl_476 = true :=
  (List.all_eq_true.mp shard02_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_481 : checkLinearDCert dict74Exec word_481 cf_481 = true :=
  (List.all_eq_true.mp shard02_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_482 : checkLinearDCert dict74Exec word_482 cf_482 = true :=
  (List.all_eq_true.mp shard02_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_486 : checkLinearDCert dict74Exec word_486 cf_486 = true :=
  (List.all_eq_true.mp shard02_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_494 : checkLinearDCert dict74Exec word_494 cf_494 = true :=
  (List.all_eq_true.mp shard02_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_522 : checkLinearDCert dict74Exec word_522 cf_522 = true :=
  (List.all_eq_true.mp shard02_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_533 : checkLinearCFCert dict74Exec word_533 ms_533 cf_533 eqR_533 eqI_533 lbl_533 = true :=
  (List.all_eq_true.mp shard02_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_543 : checkLinearCFCert dict74Exec word_543 ms_543 cf_543 eqR_543 eqI_543 lbl_543 = true :=
  (List.all_eq_true.mp shard02_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_550 : checkLinearCFCert dict74Exec word_550 ms_550 cf_550 eqR_550 eqI_550 lbl_550 = true :=
  (List.all_eq_true.mp shard02_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_583 : checkLinearCMCert dict74Exec word_583 ms_583 cf_583 eqR_583 eqI_583 lbl_583 = true :=
  (List.all_eq_true.mp shard02_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_598 : checkLinearCFCert dict74Exec word_598 ms_598 cf_598 eqR_598 eqI_598 lbl_598 = true :=
  (List.all_eq_true.mp shard02_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_616 : checkLinearCFCert dict74Exec word_616 ms_616 cf_616 eqR_616 eqI_616 lbl_616 = true :=
  (List.all_eq_true.mp shard02_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_622 : checkLinearCFCert dict74Exec word_622 ms_622 cf_622 eqR_622 eqI_622 lbl_622 = true :=
  (List.all_eq_true.mp shard02_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_631 : checkLinearDCert dict74Exec word_631 cf_631 = true :=
  (List.all_eq_true.mp shard02_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
