import FastTangleData586

/-! # FastTangleCertShard08: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard08 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearDCert dict74Exec word_1 cf_1
          else
            if i < 2 then
              checkLinearDCert dict74Exec word_12 cf_12
            else
              checkLinearDCert dict74Exec word_17 cf_17
        else
          if i < 4 then
            checkLinearDCert dict74Exec word_43 cf_43
          else
            if i < 5 then
              checkLinearCMCert dict74Exec word_65 ms_65 cf_65 eqR_65 eqI_65 lbl_65
            else
              checkLinearDCert dict74Exec word_71 cf_71
      else
        if i < 9 then
          if i < 7 then
            checkLinearDCert dict74Exec word_75 cf_75
          else
            if i < 8 then
              checkLinearDCert dict74Exec word_110 cf_110
            else
              checkLinearDCert dict74Exec word_119 cf_119
        else
          if i < 10 then
            checkLinearCMCert dict74Exec word_127 ms_127 cf_127 eqR_127 eqI_127 lbl_127
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_138 ms_138 cf_138 eqR_138 eqI_138 lbl_138
            else
              checkLinearCMCert dict74Exec word_151 ms_151 cf_151 eqR_151 eqI_151 lbl_151
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearDCert dict74Exec word_156 cf_156
          else
            if i < 14 then
              checkLinearDCert dict74Exec word_167 cf_167
            else
              checkLinearDCert dict74Exec word_176 cf_176
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_191 ms_191 cf_191 eqR_191 eqI_191 lbl_191
          else
            if i < 17 then
              checkLinearCFCert dict74Exec word_199 ms_199 cf_199 eqR_199 eqI_199 lbl_199
            else
              checkLinearCFCert dict74Exec word_220 ms_220 cf_220 eqR_220 eqI_220 lbl_220
      else
        if i < 21 then
          if i < 19 then
            checkLinearCFCert dict74Exec word_229 ms_229 cf_229 eqR_229 eqI_229 lbl_229
          else
            if i < 20 then
              checkLinearCFCert dict74Exec word_256 ms_256 cf_256 eqR_256 eqI_256 lbl_256
            else
              checkLinearCFCert dict74Exec word_264 ms_264 cf_264 eqR_264 eqI_264 lbl_264
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_285 ms_285 cf_285 eqR_285 eqI_285 lbl_285
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_292 ms_292 cf_292 eqR_292 eqI_292 lbl_292
            else
              checkLinearDCert dict74Exec word_312 cf_312
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_321 ms_321 cf_321 eqR_321 eqI_321 lbl_321
          else
            if i < 26 then
              checkLinearCFCert dict74Exec word_327 ms_327 cf_327 eqR_327 eqI_327 lbl_327
            else
              checkLinearCFCert dict74Exec word_333 ms_333 cf_333 eqR_333 eqI_333 lbl_333
        else
          if i < 28 then
            checkLinearCFCert dict74Exec word_340 ms_340 cf_340 eqR_340 eqI_340 lbl_340
          else
            if i < 29 then
              checkLinearDCert dict74Exec word_351 cf_351
            else
              checkLinearDCert dict74Exec word_359 cf_359
      else
        if i < 33 then
          if i < 31 then
            checkLinearDCert dict74Exec word_383 cf_383
          else
            if i < 32 then
              checkBowtieDCert dict74Exec bword_391 cf_391
            else
              checkLinearCFCert dict74Exec word_410 ms_410 cf_410 eqR_410 eqI_410 lbl_410
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_430 ms_430 cf_430 eqR_430 eqI_430 lbl_430
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_435 ms_435 cf_435 eqR_435 eqI_435 lbl_435
            else
              checkLinearDCert dict74Exec word_450 cf_450
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_459 ms_459 cf_459 eqR_459 eqI_459 lbl_459
          else
            if i < 38 then
              checkLinearCMCert dict74Exec word_469 ms_469 cf_469 eqR_469 eqI_469 lbl_469
            else
              checkLinearCFCert dict74Exec word_500 ms_500 cf_500 eqR_500 eqI_500 lbl_500
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_509 ms_509 cf_509 eqR_509 eqI_509 lbl_509
          else
            if i < 41 then
              checkLinearCFCert dict74Exec word_520 ms_520 cf_520 eqR_520 eqI_520 lbl_520
            else
              checkLinearDCert dict74Exec word_529 cf_529
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_554 ms_554 cf_554 eqR_554 eqI_554 lbl_554
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_570 cf_570
            else
              checkLinearDCert dict74Exec word_572 cf_572
        else
          if i < 47 then
            if i < 46 then
              checkLinearDCert dict74Exec word_579 cf_579
            else
              checkLinearDCert dict74Exec word_589 cf_589
          else
            if i < 48 then
              checkLinearCFCert dict74Exec word_603 ms_603 cf_603 eqR_603 eqI_603 lbl_603
            else
              checkLinearCMCert dict74Exec word_614 ms_614 cf_614 eqR_614 eqI_614 lbl_614

theorem shard08_all_ok : (List.range 49).all checkShard08 = true := by
  native_decide

theorem cert_1 : checkLinearDCert dict74Exec word_1 cf_1 = true :=
  (List.all_eq_true.mp shard08_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_12 : checkLinearDCert dict74Exec word_12 cf_12 = true :=
  (List.all_eq_true.mp shard08_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_17 : checkLinearDCert dict74Exec word_17 cf_17 = true :=
  (List.all_eq_true.mp shard08_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_43 : checkLinearDCert dict74Exec word_43 cf_43 = true :=
  (List.all_eq_true.mp shard08_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_65 : checkLinearCMCert dict74Exec word_65 ms_65 cf_65 eqR_65 eqI_65 lbl_65 = true :=
  (List.all_eq_true.mp shard08_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_71 : checkLinearDCert dict74Exec word_71 cf_71 = true :=
  (List.all_eq_true.mp shard08_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_75 : checkLinearDCert dict74Exec word_75 cf_75 = true :=
  (List.all_eq_true.mp shard08_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_110 : checkLinearDCert dict74Exec word_110 cf_110 = true :=
  (List.all_eq_true.mp shard08_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_119 : checkLinearDCert dict74Exec word_119 cf_119 = true :=
  (List.all_eq_true.mp shard08_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_127 : checkLinearCMCert dict74Exec word_127 ms_127 cf_127 eqR_127 eqI_127 lbl_127 = true :=
  (List.all_eq_true.mp shard08_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_138 : checkLinearCFCert dict74Exec word_138 ms_138 cf_138 eqR_138 eqI_138 lbl_138 = true :=
  (List.all_eq_true.mp shard08_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_151 : checkLinearCMCert dict74Exec word_151 ms_151 cf_151 eqR_151 eqI_151 lbl_151 = true :=
  (List.all_eq_true.mp shard08_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_156 : checkLinearDCert dict74Exec word_156 cf_156 = true :=
  (List.all_eq_true.mp shard08_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_167 : checkLinearDCert dict74Exec word_167 cf_167 = true :=
  (List.all_eq_true.mp shard08_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_176 : checkLinearDCert dict74Exec word_176 cf_176 = true :=
  (List.all_eq_true.mp shard08_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_191 : checkLinearCFCert dict74Exec word_191 ms_191 cf_191 eqR_191 eqI_191 lbl_191 = true :=
  (List.all_eq_true.mp shard08_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_199 : checkLinearCFCert dict74Exec word_199 ms_199 cf_199 eqR_199 eqI_199 lbl_199 = true :=
  (List.all_eq_true.mp shard08_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_220 : checkLinearCFCert dict74Exec word_220 ms_220 cf_220 eqR_220 eqI_220 lbl_220 = true :=
  (List.all_eq_true.mp shard08_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_229 : checkLinearCFCert dict74Exec word_229 ms_229 cf_229 eqR_229 eqI_229 lbl_229 = true :=
  (List.all_eq_true.mp shard08_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_256 : checkLinearCFCert dict74Exec word_256 ms_256 cf_256 eqR_256 eqI_256 lbl_256 = true :=
  (List.all_eq_true.mp shard08_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_264 : checkLinearCFCert dict74Exec word_264 ms_264 cf_264 eqR_264 eqI_264 lbl_264 = true :=
  (List.all_eq_true.mp shard08_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_285 : checkLinearCFCert dict74Exec word_285 ms_285 cf_285 eqR_285 eqI_285 lbl_285 = true :=
  (List.all_eq_true.mp shard08_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_292 : checkLinearCFCert dict74Exec word_292 ms_292 cf_292 eqR_292 eqI_292 lbl_292 = true :=
  (List.all_eq_true.mp shard08_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_312 : checkLinearDCert dict74Exec word_312 cf_312 = true :=
  (List.all_eq_true.mp shard08_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_321 : checkLinearCFCert dict74Exec word_321 ms_321 cf_321 eqR_321 eqI_321 lbl_321 = true :=
  (List.all_eq_true.mp shard08_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_327 : checkLinearCFCert dict74Exec word_327 ms_327 cf_327 eqR_327 eqI_327 lbl_327 = true :=
  (List.all_eq_true.mp shard08_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_333 : checkLinearCFCert dict74Exec word_333 ms_333 cf_333 eqR_333 eqI_333 lbl_333 = true :=
  (List.all_eq_true.mp shard08_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_340 : checkLinearCFCert dict74Exec word_340 ms_340 cf_340 eqR_340 eqI_340 lbl_340 = true :=
  (List.all_eq_true.mp shard08_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_351 : checkLinearDCert dict74Exec word_351 cf_351 = true :=
  (List.all_eq_true.mp shard08_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_359 : checkLinearDCert dict74Exec word_359 cf_359 = true :=
  (List.all_eq_true.mp shard08_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_383 : checkLinearDCert dict74Exec word_383 cf_383 = true :=
  (List.all_eq_true.mp shard08_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_391 : checkBowtieDCert dict74Exec bword_391 cf_391 = true :=
  (List.all_eq_true.mp shard08_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_410 : checkLinearCFCert dict74Exec word_410 ms_410 cf_410 eqR_410 eqI_410 lbl_410 = true :=
  (List.all_eq_true.mp shard08_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_430 : checkLinearCFCert dict74Exec word_430 ms_430 cf_430 eqR_430 eqI_430 lbl_430 = true :=
  (List.all_eq_true.mp shard08_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_435 : checkLinearCFCert dict74Exec word_435 ms_435 cf_435 eqR_435 eqI_435 lbl_435 = true :=
  (List.all_eq_true.mp shard08_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_450 : checkLinearDCert dict74Exec word_450 cf_450 = true :=
  (List.all_eq_true.mp shard08_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_459 : checkLinearCFCert dict74Exec word_459 ms_459 cf_459 eqR_459 eqI_459 lbl_459 = true :=
  (List.all_eq_true.mp shard08_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_469 : checkLinearCMCert dict74Exec word_469 ms_469 cf_469 eqR_469 eqI_469 lbl_469 = true :=
  (List.all_eq_true.mp shard08_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_500 : checkLinearCFCert dict74Exec word_500 ms_500 cf_500 eqR_500 eqI_500 lbl_500 = true :=
  (List.all_eq_true.mp shard08_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_509 : checkLinearCFCert dict74Exec word_509 ms_509 cf_509 eqR_509 eqI_509 lbl_509 = true :=
  (List.all_eq_true.mp shard08_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_520 : checkLinearCFCert dict74Exec word_520 ms_520 cf_520 eqR_520 eqI_520 lbl_520 = true :=
  (List.all_eq_true.mp shard08_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_529 : checkLinearDCert dict74Exec word_529 cf_529 = true :=
  (List.all_eq_true.mp shard08_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_554 : checkLinearCFCert dict74Exec word_554 ms_554 cf_554 eqR_554 eqI_554 lbl_554 = true :=
  (List.all_eq_true.mp shard08_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_570 : checkLinearDCert dict74Exec word_570 cf_570 = true :=
  (List.all_eq_true.mp shard08_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_572 : checkLinearDCert dict74Exec word_572 cf_572 = true :=
  (List.all_eq_true.mp shard08_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_579 : checkLinearDCert dict74Exec word_579 cf_579 = true :=
  (List.all_eq_true.mp shard08_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_589 : checkLinearDCert dict74Exec word_589 cf_589 = true :=
  (List.all_eq_true.mp shard08_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_603 : checkLinearCFCert dict74Exec word_603 ms_603 cf_603 eqR_603 eqI_603 lbl_603 = true :=
  (List.all_eq_true.mp shard08_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_614 : checkLinearCMCert dict74Exec word_614 ms_614 cf_614 eqR_614 eqI_614 lbl_614 = true :=
  (List.all_eq_true.mp shard08_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
