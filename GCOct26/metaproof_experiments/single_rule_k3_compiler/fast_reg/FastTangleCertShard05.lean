import FastTangleData586

/-! # FastTangleCertShard05: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard05 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearDCert dict74Exec word_4 cf_4
          else
            if i < 2 then
              checkLinearCMCert dict74Exec word_14 ms_14 cf_14 eqR_14 eqI_14 lbl_14
            else
              checkLinearDCert dict74Exec word_27 cf_27
        else
          if i < 4 then
            checkLinearDCert dict74Exec word_45 cf_45
          else
            if i < 5 then
              checkLinearDCert dict74Exec word_49 cf_49
            else
              checkLinearDCert dict74Exec word_60 cf_60
      else
        if i < 9 then
          if i < 7 then
            checkLinearCFCert dict74Exec word_62 ms_62 cf_62 eqR_62 eqI_62 lbl_62
          else
            if i < 8 then
              checkLinearDCert dict74Exec word_80 cf_80
            else
              checkWheelDCert cf_99
        else
          if i < 10 then
            checkLinearCFCert dict74Exec word_103 ms_103 cf_103 eqR_103 eqI_103 lbl_103
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_122 ms_122 cf_122 eqR_122 eqI_122 lbl_122
            else
              checkLinearCFCert dict74Exec word_141 ms_141 cf_141 eqR_141 eqI_141 lbl_141
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearDCert dict74Exec word_153 cf_153
          else
            if i < 14 then
              checkLinearDCert dict74Exec word_170 cf_170
            else
              checkLinearCFCert dict74Exec word_188 ms_188 cf_188 eqR_188 eqI_188 lbl_188
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_204 ms_204 cf_204 eqR_204 eqI_204 lbl_204
          else
            if i < 17 then
              checkLinearCMCert dict74Exec word_215 ms_215 cf_215 eqR_215 eqI_215 lbl_215
            else
              checkLinearCFCert dict74Exec word_232 ms_232 cf_232 eqR_232 eqI_232 lbl_232
      else
        if i < 21 then
          if i < 19 then
            checkLinearDCert dict74Exec word_242 cf_242
          else
            if i < 20 then
              checkLinearCFCert dict74Exec word_253 ms_253 cf_253 eqR_253 eqI_253 lbl_253
            else
              checkLinearCFCert dict74Exec word_270 ms_270 cf_270 eqR_270 eqI_270 lbl_270
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_280 ms_280 cf_280 eqR_280 eqI_280 lbl_280
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_295 ms_295 cf_295 eqR_295 eqI_295 lbl_295
            else
              checkLinearCFCert dict74Exec word_309 ms_309 cf_309 eqR_309 eqI_309 lbl_309
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearDCert dict74Exec word_330 cf_330
          else
            if i < 26 then
              checkLinearCFCert dict74Exec word_345 ms_345 cf_345 eqR_345 eqI_345 lbl_345
            else
              checkLinearDCert dict74Exec word_349 cf_349
        else
          if i < 28 then
            checkLinearDCert dict74Exec word_363 cf_363
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_379 ms_379 cf_379 eqR_379 eqI_379 lbl_379
            else
              checkLinearDCert dict74Exec word_388 cf_388
      else
        if i < 33 then
          if i < 31 then
            checkLinearDCert dict74Exec word_397 cf_397
          else
            if i < 32 then
              checkLinearDCert dict74Exec word_413 cf_413
            else
              checkLinearCFCert dict74Exec word_427 ms_427 cf_427 eqR_427 eqI_427 lbl_427
        else
          if i < 34 then
            checkLinearCMCert dict74Exec word_439 ms_439 cf_439 eqR_439 eqI_439 lbl_439
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_456 ms_456 cf_456 eqR_456 eqI_456 lbl_456
            else
              checkLinearCMCert dict74Exec word_461 ms_461 cf_461 eqR_461 eqI_461 lbl_461
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_473 ms_473 cf_473 eqR_473 eqI_473 lbl_473
          else
            if i < 38 then
              checkLinearCFCert dict74Exec word_497 ms_497 cf_497 eqR_497 eqI_497 lbl_497
            else
              checkLinearDCert dict74Exec word_514 cf_514
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_518 ms_518 cf_518 eqR_518 eqI_518 lbl_518
          else
            if i < 41 then
              checkLinearCFCert dict74Exec word_538 ms_538 cf_538 eqR_538 eqI_538 lbl_538
            else
              checkLinearCFCert dict74Exec word_549 ms_549 cf_549 eqR_549 eqI_549 lbl_549
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_556 ms_556 cf_556 eqR_556 eqI_556 lbl_556
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_566 cf_566
            else
              checkLinearDCert dict74Exec word_567 cf_567
        else
          if i < 47 then
            if i < 46 then
              checkLinearCFCert dict74Exec word_586 ms_586 cf_586 eqR_586 eqI_586 lbl_586
            else
              checkLinearDCert dict74Exec word_590 cf_590
          else
            if i < 48 then
              checkLinearDCert dict74Exec word_607 cf_607
            else
              checkLinearCFCert dict74Exec word_629 ms_629 cf_629 eqR_629 eqI_629 lbl_629

theorem shard05_all_ok : (List.range 49).all checkShard05 = true := by
  native_decide

theorem cert_4 : checkLinearDCert dict74Exec word_4 cf_4 = true :=
  (List.all_eq_true.mp shard05_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_14 : checkLinearCMCert dict74Exec word_14 ms_14 cf_14 eqR_14 eqI_14 lbl_14 = true :=
  (List.all_eq_true.mp shard05_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_27 : checkLinearDCert dict74Exec word_27 cf_27 = true :=
  (List.all_eq_true.mp shard05_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_45 : checkLinearDCert dict74Exec word_45 cf_45 = true :=
  (List.all_eq_true.mp shard05_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_49 : checkLinearDCert dict74Exec word_49 cf_49 = true :=
  (List.all_eq_true.mp shard05_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_60 : checkLinearDCert dict74Exec word_60 cf_60 = true :=
  (List.all_eq_true.mp shard05_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_62 : checkLinearCFCert dict74Exec word_62 ms_62 cf_62 eqR_62 eqI_62 lbl_62 = true :=
  (List.all_eq_true.mp shard05_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_80 : checkLinearDCert dict74Exec word_80 cf_80 = true :=
  (List.all_eq_true.mp shard05_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_99 : checkWheelDCert cf_99 = true :=
  (List.all_eq_true.mp shard05_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_103 : checkLinearCFCert dict74Exec word_103 ms_103 cf_103 eqR_103 eqI_103 lbl_103 = true :=
  (List.all_eq_true.mp shard05_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_122 : checkLinearCFCert dict74Exec word_122 ms_122 cf_122 eqR_122 eqI_122 lbl_122 = true :=
  (List.all_eq_true.mp shard05_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_141 : checkLinearCFCert dict74Exec word_141 ms_141 cf_141 eqR_141 eqI_141 lbl_141 = true :=
  (List.all_eq_true.mp shard05_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_153 : checkLinearDCert dict74Exec word_153 cf_153 = true :=
  (List.all_eq_true.mp shard05_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_170 : checkLinearDCert dict74Exec word_170 cf_170 = true :=
  (List.all_eq_true.mp shard05_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_188 : checkLinearCFCert dict74Exec word_188 ms_188 cf_188 eqR_188 eqI_188 lbl_188 = true :=
  (List.all_eq_true.mp shard05_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_204 : checkLinearCFCert dict74Exec word_204 ms_204 cf_204 eqR_204 eqI_204 lbl_204 = true :=
  (List.all_eq_true.mp shard05_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_215 : checkLinearCMCert dict74Exec word_215 ms_215 cf_215 eqR_215 eqI_215 lbl_215 = true :=
  (List.all_eq_true.mp shard05_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_232 : checkLinearCFCert dict74Exec word_232 ms_232 cf_232 eqR_232 eqI_232 lbl_232 = true :=
  (List.all_eq_true.mp shard05_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_242 : checkLinearDCert dict74Exec word_242 cf_242 = true :=
  (List.all_eq_true.mp shard05_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_253 : checkLinearCFCert dict74Exec word_253 ms_253 cf_253 eqR_253 eqI_253 lbl_253 = true :=
  (List.all_eq_true.mp shard05_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_270 : checkLinearCFCert dict74Exec word_270 ms_270 cf_270 eqR_270 eqI_270 lbl_270 = true :=
  (List.all_eq_true.mp shard05_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_280 : checkLinearCFCert dict74Exec word_280 ms_280 cf_280 eqR_280 eqI_280 lbl_280 = true :=
  (List.all_eq_true.mp shard05_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_295 : checkLinearCFCert dict74Exec word_295 ms_295 cf_295 eqR_295 eqI_295 lbl_295 = true :=
  (List.all_eq_true.mp shard05_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_309 : checkLinearCFCert dict74Exec word_309 ms_309 cf_309 eqR_309 eqI_309 lbl_309 = true :=
  (List.all_eq_true.mp shard05_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_330 : checkLinearDCert dict74Exec word_330 cf_330 = true :=
  (List.all_eq_true.mp shard05_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_345 : checkLinearCFCert dict74Exec word_345 ms_345 cf_345 eqR_345 eqI_345 lbl_345 = true :=
  (List.all_eq_true.mp shard05_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_349 : checkLinearDCert dict74Exec word_349 cf_349 = true :=
  (List.all_eq_true.mp shard05_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_363 : checkLinearDCert dict74Exec word_363 cf_363 = true :=
  (List.all_eq_true.mp shard05_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_379 : checkLinearCFCert dict74Exec word_379 ms_379 cf_379 eqR_379 eqI_379 lbl_379 = true :=
  (List.all_eq_true.mp shard05_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_388 : checkLinearDCert dict74Exec word_388 cf_388 = true :=
  (List.all_eq_true.mp shard05_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_397 : checkLinearDCert dict74Exec word_397 cf_397 = true :=
  (List.all_eq_true.mp shard05_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_413 : checkLinearDCert dict74Exec word_413 cf_413 = true :=
  (List.all_eq_true.mp shard05_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_427 : checkLinearCFCert dict74Exec word_427 ms_427 cf_427 eqR_427 eqI_427 lbl_427 = true :=
  (List.all_eq_true.mp shard05_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_439 : checkLinearCMCert dict74Exec word_439 ms_439 cf_439 eqR_439 eqI_439 lbl_439 = true :=
  (List.all_eq_true.mp shard05_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_456 : checkLinearCFCert dict74Exec word_456 ms_456 cf_456 eqR_456 eqI_456 lbl_456 = true :=
  (List.all_eq_true.mp shard05_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_461 : checkLinearCMCert dict74Exec word_461 ms_461 cf_461 eqR_461 eqI_461 lbl_461 = true :=
  (List.all_eq_true.mp shard05_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_473 : checkLinearCFCert dict74Exec word_473 ms_473 cf_473 eqR_473 eqI_473 lbl_473 = true :=
  (List.all_eq_true.mp shard05_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_497 : checkLinearCFCert dict74Exec word_497 ms_497 cf_497 eqR_497 eqI_497 lbl_497 = true :=
  (List.all_eq_true.mp shard05_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_514 : checkLinearDCert dict74Exec word_514 cf_514 = true :=
  (List.all_eq_true.mp shard05_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_518 : checkLinearCFCert dict74Exec word_518 ms_518 cf_518 eqR_518 eqI_518 lbl_518 = true :=
  (List.all_eq_true.mp shard05_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_538 : checkLinearCFCert dict74Exec word_538 ms_538 cf_538 eqR_538 eqI_538 lbl_538 = true :=
  (List.all_eq_true.mp shard05_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_549 : checkLinearCFCert dict74Exec word_549 ms_549 cf_549 eqR_549 eqI_549 lbl_549 = true :=
  (List.all_eq_true.mp shard05_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_556 : checkLinearCFCert dict74Exec word_556 ms_556 cf_556 eqR_556 eqI_556 lbl_556 = true :=
  (List.all_eq_true.mp shard05_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_566 : checkLinearDCert dict74Exec word_566 cf_566 = true :=
  (List.all_eq_true.mp shard05_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_567 : checkLinearDCert dict74Exec word_567 cf_567 = true :=
  (List.all_eq_true.mp shard05_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_586 : checkLinearCFCert dict74Exec word_586 ms_586 cf_586 eqR_586 eqI_586 lbl_586 = true :=
  (List.all_eq_true.mp shard05_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_590 : checkLinearDCert dict74Exec word_590 cf_590 = true :=
  (List.all_eq_true.mp shard05_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_607 : checkLinearDCert dict74Exec word_607 cf_607 = true :=
  (List.all_eq_true.mp shard05_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_629 : checkLinearCFCert dict74Exec word_629 ms_629 cf_629 eqR_629 eqI_629 lbl_629 = true :=
  (List.all_eq_true.mp shard05_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
