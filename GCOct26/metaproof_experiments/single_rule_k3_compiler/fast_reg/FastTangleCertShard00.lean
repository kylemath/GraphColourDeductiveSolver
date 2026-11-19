import FastTangleData586

/-! # FastTangleCertShard00: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard00 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearCFCert dict74Exec word_25 ms_25 cf_25 eqR_25 eqI_25 lbl_25
          else
            if i < 2 then
              checkLinearDCert dict74Exec word_26 cf_26
            else
              checkLinearDCert dict74Exec word_32 cf_32
        else
          if i < 4 then
            checkLinearCFCert dict74Exec word_33 ms_33 cf_33 eqR_33 eqI_33 lbl_33
          else
            if i < 5 then
              checkLinearCFCert dict74Exec word_54 ms_54 cf_54 eqR_54 eqI_54 lbl_54
            else
              checkLinearCFCert dict74Exec word_55 ms_55 cf_55 eqR_55 eqI_55 lbl_55
      else
        if i < 9 then
          if i < 7 then
            checkLinearCMCert dict74Exec word_89 ms_89 cf_89 eqR_89 eqI_89 lbl_89
          else
            if i < 8 then
              checkLinearDCert dict74Exec word_90 cf_90
            else
              checkLinearDCert dict74Exec word_91 cf_91
        else
          if i < 10 then
            checkLinearCFCert dict74Exec word_94 ms_94 cf_94 eqR_94 eqI_94 lbl_94
          else
            if i < 11 then
              checkLinearDCert dict74Exec word_133 cf_133
            else
              checkLinearCFCert dict74Exec word_134 ms_134 cf_134 eqR_134 eqI_134 lbl_134
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearDCert dict74Exec word_146 cf_146
          else
            if i < 14 then
              checkLinearCFCert dict74Exec word_147 ms_147 cf_147 eqR_147 eqI_147 lbl_147
            else
              checkLinearCFCert dict74Exec word_181 ms_181 cf_181 eqR_181 eqI_181 lbl_181
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_183 ms_183 cf_183 eqR_183 eqI_183 lbl_183
          else
            if i < 17 then
              checkLinearCFCert dict74Exec word_213 ms_213 cf_213 eqR_213 eqI_213 lbl_213
            else
              checkLinearCFCert dict74Exec word_217 ms_217 cf_217 eqR_217 eqI_217 lbl_217
      else
        if i < 21 then
          if i < 19 then
            checkLinearDCert dict74Exec word_239 cf_239
          else
            if i < 20 then
              checkWheelDCert cf_240
            else
              checkLinearDCert dict74Exec word_247 cf_247
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_249 ms_249 cf_249 eqR_249 eqI_249 lbl_249
          else
            if i < 23 then
              checkLinearDCert dict74Exec word_275 cf_275
            else
              checkLinearCFCert dict74Exec word_284 ms_284 cf_284 eqR_284 eqI_284 lbl_284
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_301 ms_301 cf_301 eqR_301 eqI_301 lbl_301
          else
            if i < 26 then
              checkLinearCFCert dict74Exec word_303 ms_303 cf_303 eqR_303 eqI_303 lbl_303
            else
              checkLinearCMCert dict74Exec word_370 ms_370 cf_370 eqR_370 eqI_370 lbl_370
        else
          if i < 28 then
            checkLinearCMCert dict74Exec word_371 ms_371 cf_371 eqR_371 eqI_371 lbl_371
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_402 ms_402 cf_402 eqR_402 eqI_402 lbl_402
            else
              checkLinearCFCert dict74Exec word_403 ms_403 cf_403 eqR_403 eqI_403 lbl_403
      else
        if i < 33 then
          if i < 31 then
            checkLinearCFCert dict74Exec word_418 ms_418 cf_418 eqR_418 eqI_418 lbl_418
          else
            if i < 32 then
              checkLinearDCert dict74Exec word_419 cf_419
            else
              checkLinearCFCert dict74Exec word_447 ms_447 cf_447 eqR_447 eqI_447 lbl_447
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_448 ms_448 cf_448 eqR_448 eqI_448 lbl_448
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_478 ms_478 cf_478 eqR_478 eqI_478 lbl_478
            else
              checkLinearCFCert dict74Exec word_479 ms_479 cf_479 eqR_479 eqI_479 lbl_479
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearDCert dict74Exec word_484 cf_484
          else
            if i < 38 then
              checkLinearCFCert dict74Exec word_489 ms_489 cf_489 eqR_489 eqI_489 lbl_489
            else
              checkLinearDCert dict74Exec word_490 cf_490
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_492 ms_492 cf_492 eqR_492 eqI_492 lbl_492
          else
            if i < 41 then
              checkLinearCFCert dict74Exec word_540 ms_540 cf_540 eqR_540 eqI_540 lbl_540
            else
              checkLinearCFCert dict74Exec word_541 ms_541 cf_541 eqR_541 eqI_541 lbl_541
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_558 ms_558 cf_558 eqR_558 eqI_558 lbl_558
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_564 cf_564
            else
              checkLinearDCert dict74Exec word_605 cf_605
        else
          if i < 47 then
            if i < 46 then
              checkLinearDCert dict74Exec word_609 cf_609
            else
              checkLinearCFCert dict74Exec word_625 ms_625 cf_625 eqR_625 eqI_625 lbl_625
          else
            if i < 48 then
              checkLinearCFCert dict74Exec word_626 ms_626 cf_626 eqR_626 eqI_626 lbl_626
            else
              checkLinearDCert dict74Exec word_627 cf_627

theorem shard00_all_ok : (List.range 49).all checkShard00 = true := by
  native_decide

theorem cert_25 : checkLinearCFCert dict74Exec word_25 ms_25 cf_25 eqR_25 eqI_25 lbl_25 = true :=
  (List.all_eq_true.mp shard00_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_26 : checkLinearDCert dict74Exec word_26 cf_26 = true :=
  (List.all_eq_true.mp shard00_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_32 : checkLinearDCert dict74Exec word_32 cf_32 = true :=
  (List.all_eq_true.mp shard00_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_33 : checkLinearCFCert dict74Exec word_33 ms_33 cf_33 eqR_33 eqI_33 lbl_33 = true :=
  (List.all_eq_true.mp shard00_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_54 : checkLinearCFCert dict74Exec word_54 ms_54 cf_54 eqR_54 eqI_54 lbl_54 = true :=
  (List.all_eq_true.mp shard00_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_55 : checkLinearCFCert dict74Exec word_55 ms_55 cf_55 eqR_55 eqI_55 lbl_55 = true :=
  (List.all_eq_true.mp shard00_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_89 : checkLinearCMCert dict74Exec word_89 ms_89 cf_89 eqR_89 eqI_89 lbl_89 = true :=
  (List.all_eq_true.mp shard00_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_90 : checkLinearDCert dict74Exec word_90 cf_90 = true :=
  (List.all_eq_true.mp shard00_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_91 : checkLinearDCert dict74Exec word_91 cf_91 = true :=
  (List.all_eq_true.mp shard00_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_94 : checkLinearCFCert dict74Exec word_94 ms_94 cf_94 eqR_94 eqI_94 lbl_94 = true :=
  (List.all_eq_true.mp shard00_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_133 : checkLinearDCert dict74Exec word_133 cf_133 = true :=
  (List.all_eq_true.mp shard00_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_134 : checkLinearCFCert dict74Exec word_134 ms_134 cf_134 eqR_134 eqI_134 lbl_134 = true :=
  (List.all_eq_true.mp shard00_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_146 : checkLinearDCert dict74Exec word_146 cf_146 = true :=
  (List.all_eq_true.mp shard00_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_147 : checkLinearCFCert dict74Exec word_147 ms_147 cf_147 eqR_147 eqI_147 lbl_147 = true :=
  (List.all_eq_true.mp shard00_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_181 : checkLinearCFCert dict74Exec word_181 ms_181 cf_181 eqR_181 eqI_181 lbl_181 = true :=
  (List.all_eq_true.mp shard00_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_183 : checkLinearCFCert dict74Exec word_183 ms_183 cf_183 eqR_183 eqI_183 lbl_183 = true :=
  (List.all_eq_true.mp shard00_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_213 : checkLinearCFCert dict74Exec word_213 ms_213 cf_213 eqR_213 eqI_213 lbl_213 = true :=
  (List.all_eq_true.mp shard00_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_217 : checkLinearCFCert dict74Exec word_217 ms_217 cf_217 eqR_217 eqI_217 lbl_217 = true :=
  (List.all_eq_true.mp shard00_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_239 : checkLinearDCert dict74Exec word_239 cf_239 = true :=
  (List.all_eq_true.mp shard00_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_240 : checkWheelDCert cf_240 = true :=
  (List.all_eq_true.mp shard00_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_247 : checkLinearDCert dict74Exec word_247 cf_247 = true :=
  (List.all_eq_true.mp shard00_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_249 : checkLinearCFCert dict74Exec word_249 ms_249 cf_249 eqR_249 eqI_249 lbl_249 = true :=
  (List.all_eq_true.mp shard00_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_275 : checkLinearDCert dict74Exec word_275 cf_275 = true :=
  (List.all_eq_true.mp shard00_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_284 : checkLinearCFCert dict74Exec word_284 ms_284 cf_284 eqR_284 eqI_284 lbl_284 = true :=
  (List.all_eq_true.mp shard00_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_301 : checkLinearCFCert dict74Exec word_301 ms_301 cf_301 eqR_301 eqI_301 lbl_301 = true :=
  (List.all_eq_true.mp shard00_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_303 : checkLinearCFCert dict74Exec word_303 ms_303 cf_303 eqR_303 eqI_303 lbl_303 = true :=
  (List.all_eq_true.mp shard00_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_370 : checkLinearCMCert dict74Exec word_370 ms_370 cf_370 eqR_370 eqI_370 lbl_370 = true :=
  (List.all_eq_true.mp shard00_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_371 : checkLinearCMCert dict74Exec word_371 ms_371 cf_371 eqR_371 eqI_371 lbl_371 = true :=
  (List.all_eq_true.mp shard00_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_402 : checkLinearCFCert dict74Exec word_402 ms_402 cf_402 eqR_402 eqI_402 lbl_402 = true :=
  (List.all_eq_true.mp shard00_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_403 : checkLinearCFCert dict74Exec word_403 ms_403 cf_403 eqR_403 eqI_403 lbl_403 = true :=
  (List.all_eq_true.mp shard00_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_418 : checkLinearCFCert dict74Exec word_418 ms_418 cf_418 eqR_418 eqI_418 lbl_418 = true :=
  (List.all_eq_true.mp shard00_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_419 : checkLinearDCert dict74Exec word_419 cf_419 = true :=
  (List.all_eq_true.mp shard00_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_447 : checkLinearCFCert dict74Exec word_447 ms_447 cf_447 eqR_447 eqI_447 lbl_447 = true :=
  (List.all_eq_true.mp shard00_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_448 : checkLinearCFCert dict74Exec word_448 ms_448 cf_448 eqR_448 eqI_448 lbl_448 = true :=
  (List.all_eq_true.mp shard00_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_478 : checkLinearCFCert dict74Exec word_478 ms_478 cf_478 eqR_478 eqI_478 lbl_478 = true :=
  (List.all_eq_true.mp shard00_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_479 : checkLinearCFCert dict74Exec word_479 ms_479 cf_479 eqR_479 eqI_479 lbl_479 = true :=
  (List.all_eq_true.mp shard00_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_484 : checkLinearDCert dict74Exec word_484 cf_484 = true :=
  (List.all_eq_true.mp shard00_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_489 : checkLinearCFCert dict74Exec word_489 ms_489 cf_489 eqR_489 eqI_489 lbl_489 = true :=
  (List.all_eq_true.mp shard00_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_490 : checkLinearDCert dict74Exec word_490 cf_490 = true :=
  (List.all_eq_true.mp shard00_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_492 : checkLinearCFCert dict74Exec word_492 ms_492 cf_492 eqR_492 eqI_492 lbl_492 = true :=
  (List.all_eq_true.mp shard00_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_540 : checkLinearCFCert dict74Exec word_540 ms_540 cf_540 eqR_540 eqI_540 lbl_540 = true :=
  (List.all_eq_true.mp shard00_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_541 : checkLinearCFCert dict74Exec word_541 ms_541 cf_541 eqR_541 eqI_541 lbl_541 = true :=
  (List.all_eq_true.mp shard00_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_558 : checkLinearCFCert dict74Exec word_558 ms_558 cf_558 eqR_558 eqI_558 lbl_558 = true :=
  (List.all_eq_true.mp shard00_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_564 : checkLinearDCert dict74Exec word_564 cf_564 = true :=
  (List.all_eq_true.mp shard00_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_605 : checkLinearDCert dict74Exec word_605 cf_605 = true :=
  (List.all_eq_true.mp shard00_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_609 : checkLinearDCert dict74Exec word_609 cf_609 = true :=
  (List.all_eq_true.mp shard00_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_625 : checkLinearCFCert dict74Exec word_625 ms_625 cf_625 eqR_625 eqI_625 lbl_625 = true :=
  (List.all_eq_true.mp shard00_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_626 : checkLinearCFCert dict74Exec word_626 ms_626 cf_626 eqR_626 eqI_626 lbl_626 = true :=
  (List.all_eq_true.mp shard00_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_627 : checkLinearDCert dict74Exec word_627 cf_627 = true :=
  (List.all_eq_true.mp shard00_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
