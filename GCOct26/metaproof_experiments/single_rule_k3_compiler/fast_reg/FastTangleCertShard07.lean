import FastTangleData586

/-! # FastTangleCertShard07: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard07 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearDCert dict74Exec word_13 cf_13
          else
            if i < 2 then
              checkLinearDCert dict74Exec word_16 cf_16
            else
              checkLinearDCert dict74Exec word_23 cf_23
        else
          if i < 4 then
            checkLinearCFCert dict74Exec word_46 ms_46 cf_46 eqR_46 eqI_46 lbl_46
          else
            if i < 5 then
              checkLinearDCert dict74Exec word_64 cf_64
            else
              checkLinearDCert dict74Exec word_70 cf_70
      else
        if i < 9 then
          if i < 7 then
            checkBowtieDCert dict74Exec bword_76 cf_76
          else
            if i < 8 then
              checkLinearDCert dict74Exec word_78 cf_78
            else
              checkLinearDCert dict74Exec word_106 cf_106
        else
          if i < 10 then
            checkLinearDCert dict74Exec word_120 cf_120
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_126 ms_126 cf_126 eqR_126 eqI_126 lbl_126
            else
              checkLinearCFCert dict74Exec word_139 ms_139 cf_139 eqR_139 eqI_139 lbl_139
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearDCert dict74Exec word_155 cf_155
          else
            if i < 14 then
              checkLinearCMCert dict74Exec word_168 ms_168 cf_168 eqR_168 eqI_168 lbl_168
            else
              checkLinearCFCert dict74Exec word_178 ms_178 cf_178 eqR_178 eqI_178 lbl_178
        else
          if i < 16 then
            checkLinearDCert dict74Exec word_190 cf_190
          else
            if i < 17 then
              checkLinearCFCert dict74Exec word_200 ms_200 cf_200 eqR_200 eqI_200 lbl_200
            else
              checkLinearCFCert dict74Exec word_218 ms_218 cf_218 eqR_218 eqI_218 lbl_218
      else
        if i < 21 then
          if i < 19 then
            checkLinearCFCert dict74Exec word_230 ms_230 cf_230 eqR_230 eqI_230 lbl_230
          else
            if i < 20 then
              checkLinearCFCert dict74Exec word_255 ms_255 cf_255 eqR_255 eqI_255 lbl_255
            else
              checkLinearCFCert dict74Exec word_267 ms_267 cf_267 eqR_267 eqI_267 lbl_267
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_283 ms_283 cf_283 eqR_283 eqI_283 lbl_283
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_293 ms_293 cf_293 eqR_293 eqI_293 lbl_293
            else
              checkLinearCFCert dict74Exec word_311 ms_311 cf_311 eqR_311 eqI_311 lbl_311
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_322 ms_322 cf_322 eqR_322 eqI_322 lbl_322
          else
            if i < 26 then
              checkLinearDCert dict74Exec word_328 cf_328
            else
              checkLinearDCert dict74Exec word_332 cf_332
        else
          if i < 28 then
            checkLinearCFCert dict74Exec word_341 ms_341 cf_341 eqR_341 eqI_341 lbl_341
          else
            if i < 29 then
              checkLinearDCert dict74Exec word_347 cf_347
            else
              checkLinearDCert dict74Exec word_360 cf_360
      else
        if i < 33 then
          if i < 31 then
            checkLinearCFCert dict74Exec word_381 ms_381 cf_381 eqR_381 eqI_381 lbl_381
          else
            if i < 32 then
              checkBowtieDCert dict74Exec bword_390 cf_390
            else
              checkLinearCFCert dict74Exec word_411 ms_411 cf_411 eqR_411 eqI_411 lbl_411
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_429 ms_429 cf_429 eqR_429 eqI_429 lbl_429
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_437 ms_437 cf_437 eqR_437 eqI_437 lbl_437
            else
              checkLinearCFCert dict74Exec word_451 ms_451 cf_451 eqR_451 eqI_451 lbl_451
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_458 ms_458 cf_458 eqR_458 eqI_458 lbl_458
          else
            if i < 38 then
              checkLinearCFCert dict74Exec word_470 ms_470 cf_470 eqR_470 eqI_470 lbl_470
            else
              checkLinearCFCert dict74Exec word_499 ms_499 cf_499 eqR_499 eqI_499 lbl_499
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_510 ms_510 cf_510 eqR_510 eqI_510 lbl_510
          else
            if i < 41 then
              checkLinearCMCert dict74Exec word_519 ms_519 cf_519 eqR_519 eqI_519 lbl_519
            else
              checkLinearDCert dict74Exec word_536 cf_536
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_553 ms_553 cf_553 eqR_553 eqI_553 lbl_553
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_560 cf_560
            else
              checkLinearCFCert dict74Exec word_569 ms_569 cf_569 eqR_569 eqI_569 lbl_569
        else
          if i < 47 then
            if i < 46 then
              checkLinearDCert dict74Exec word_580 cf_580
            else
              checkLinearCMCert dict74Exec word_588 ms_588 cf_588 eqR_588 eqI_588 lbl_588
          else
            if i < 48 then
              checkLinearDCert dict74Exec word_604 cf_604
            else
              checkLinearCFCert dict74Exec word_617 ms_617 cf_617 eqR_617 eqI_617 lbl_617

theorem shard07_all_ok : (List.range 49).all checkShard07 = true := by
  native_decide

theorem cert_13 : checkLinearDCert dict74Exec word_13 cf_13 = true :=
  (List.all_eq_true.mp shard07_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_16 : checkLinearDCert dict74Exec word_16 cf_16 = true :=
  (List.all_eq_true.mp shard07_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_23 : checkLinearDCert dict74Exec word_23 cf_23 = true :=
  (List.all_eq_true.mp shard07_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_46 : checkLinearCFCert dict74Exec word_46 ms_46 cf_46 eqR_46 eqI_46 lbl_46 = true :=
  (List.all_eq_true.mp shard07_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_64 : checkLinearDCert dict74Exec word_64 cf_64 = true :=
  (List.all_eq_true.mp shard07_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_70 : checkLinearDCert dict74Exec word_70 cf_70 = true :=
  (List.all_eq_true.mp shard07_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_76 : checkBowtieDCert dict74Exec bword_76 cf_76 = true :=
  (List.all_eq_true.mp shard07_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_78 : checkLinearDCert dict74Exec word_78 cf_78 = true :=
  (List.all_eq_true.mp shard07_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_106 : checkLinearDCert dict74Exec word_106 cf_106 = true :=
  (List.all_eq_true.mp shard07_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_120 : checkLinearDCert dict74Exec word_120 cf_120 = true :=
  (List.all_eq_true.mp shard07_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_126 : checkLinearCFCert dict74Exec word_126 ms_126 cf_126 eqR_126 eqI_126 lbl_126 = true :=
  (List.all_eq_true.mp shard07_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_139 : checkLinearCFCert dict74Exec word_139 ms_139 cf_139 eqR_139 eqI_139 lbl_139 = true :=
  (List.all_eq_true.mp shard07_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_155 : checkLinearDCert dict74Exec word_155 cf_155 = true :=
  (List.all_eq_true.mp shard07_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_168 : checkLinearCMCert dict74Exec word_168 ms_168 cf_168 eqR_168 eqI_168 lbl_168 = true :=
  (List.all_eq_true.mp shard07_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_178 : checkLinearCFCert dict74Exec word_178 ms_178 cf_178 eqR_178 eqI_178 lbl_178 = true :=
  (List.all_eq_true.mp shard07_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_190 : checkLinearDCert dict74Exec word_190 cf_190 = true :=
  (List.all_eq_true.mp shard07_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_200 : checkLinearCFCert dict74Exec word_200 ms_200 cf_200 eqR_200 eqI_200 lbl_200 = true :=
  (List.all_eq_true.mp shard07_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_218 : checkLinearCFCert dict74Exec word_218 ms_218 cf_218 eqR_218 eqI_218 lbl_218 = true :=
  (List.all_eq_true.mp shard07_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_230 : checkLinearCFCert dict74Exec word_230 ms_230 cf_230 eqR_230 eqI_230 lbl_230 = true :=
  (List.all_eq_true.mp shard07_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_255 : checkLinearCFCert dict74Exec word_255 ms_255 cf_255 eqR_255 eqI_255 lbl_255 = true :=
  (List.all_eq_true.mp shard07_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_267 : checkLinearCFCert dict74Exec word_267 ms_267 cf_267 eqR_267 eqI_267 lbl_267 = true :=
  (List.all_eq_true.mp shard07_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_283 : checkLinearCFCert dict74Exec word_283 ms_283 cf_283 eqR_283 eqI_283 lbl_283 = true :=
  (List.all_eq_true.mp shard07_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_293 : checkLinearCFCert dict74Exec word_293 ms_293 cf_293 eqR_293 eqI_293 lbl_293 = true :=
  (List.all_eq_true.mp shard07_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_311 : checkLinearCFCert dict74Exec word_311 ms_311 cf_311 eqR_311 eqI_311 lbl_311 = true :=
  (List.all_eq_true.mp shard07_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_322 : checkLinearCFCert dict74Exec word_322 ms_322 cf_322 eqR_322 eqI_322 lbl_322 = true :=
  (List.all_eq_true.mp shard07_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_328 : checkLinearDCert dict74Exec word_328 cf_328 = true :=
  (List.all_eq_true.mp shard07_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_332 : checkLinearDCert dict74Exec word_332 cf_332 = true :=
  (List.all_eq_true.mp shard07_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_341 : checkLinearCFCert dict74Exec word_341 ms_341 cf_341 eqR_341 eqI_341 lbl_341 = true :=
  (List.all_eq_true.mp shard07_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_347 : checkLinearDCert dict74Exec word_347 cf_347 = true :=
  (List.all_eq_true.mp shard07_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_360 : checkLinearDCert dict74Exec word_360 cf_360 = true :=
  (List.all_eq_true.mp shard07_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_381 : checkLinearCFCert dict74Exec word_381 ms_381 cf_381 eqR_381 eqI_381 lbl_381 = true :=
  (List.all_eq_true.mp shard07_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_390 : checkBowtieDCert dict74Exec bword_390 cf_390 = true :=
  (List.all_eq_true.mp shard07_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_411 : checkLinearCFCert dict74Exec word_411 ms_411 cf_411 eqR_411 eqI_411 lbl_411 = true :=
  (List.all_eq_true.mp shard07_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_429 : checkLinearCFCert dict74Exec word_429 ms_429 cf_429 eqR_429 eqI_429 lbl_429 = true :=
  (List.all_eq_true.mp shard07_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_437 : checkLinearCFCert dict74Exec word_437 ms_437 cf_437 eqR_437 eqI_437 lbl_437 = true :=
  (List.all_eq_true.mp shard07_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_451 : checkLinearCFCert dict74Exec word_451 ms_451 cf_451 eqR_451 eqI_451 lbl_451 = true :=
  (List.all_eq_true.mp shard07_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_458 : checkLinearCFCert dict74Exec word_458 ms_458 cf_458 eqR_458 eqI_458 lbl_458 = true :=
  (List.all_eq_true.mp shard07_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_470 : checkLinearCFCert dict74Exec word_470 ms_470 cf_470 eqR_470 eqI_470 lbl_470 = true :=
  (List.all_eq_true.mp shard07_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_499 : checkLinearCFCert dict74Exec word_499 ms_499 cf_499 eqR_499 eqI_499 lbl_499 = true :=
  (List.all_eq_true.mp shard07_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_510 : checkLinearCFCert dict74Exec word_510 ms_510 cf_510 eqR_510 eqI_510 lbl_510 = true :=
  (List.all_eq_true.mp shard07_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_519 : checkLinearCMCert dict74Exec word_519 ms_519 cf_519 eqR_519 eqI_519 lbl_519 = true :=
  (List.all_eq_true.mp shard07_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_536 : checkLinearDCert dict74Exec word_536 cf_536 = true :=
  (List.all_eq_true.mp shard07_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_553 : checkLinearCFCert dict74Exec word_553 ms_553 cf_553 eqR_553 eqI_553 lbl_553 = true :=
  (List.all_eq_true.mp shard07_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_560 : checkLinearDCert dict74Exec word_560 cf_560 = true :=
  (List.all_eq_true.mp shard07_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_569 : checkLinearCFCert dict74Exec word_569 ms_569 cf_569 eqR_569 eqI_569 lbl_569 = true :=
  (List.all_eq_true.mp shard07_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_580 : checkLinearDCert dict74Exec word_580 cf_580 = true :=
  (List.all_eq_true.mp shard07_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_588 : checkLinearCMCert dict74Exec word_588 ms_588 cf_588 eqR_588 eqI_588 lbl_588 = true :=
  (List.all_eq_true.mp shard07_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_604 : checkLinearDCert dict74Exec word_604 cf_604 = true :=
  (List.all_eq_true.mp shard07_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_617 : checkLinearCFCert dict74Exec word_617 ms_617 cf_617 eqR_617 eqI_617 lbl_617 = true :=
  (List.all_eq_true.mp shard07_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
