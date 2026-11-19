import FastTangleData586

/-! # FastTangleCertShard01: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard01 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearDCert dict74Exec word_24 cf_24
          else
            if i < 2 then
              checkLinearCFCert dict74Exec word_31 ms_31 cf_31 eqR_31 eqI_31 lbl_31
            else
              checkLinearCFCert dict74Exec word_34 ms_34 cf_34 eqR_34 eqI_34 lbl_34
        else
          if i < 4 then
            checkLinearDCert dict74Exec word_37 cf_37
          else
            if i < 5 then
              checkLinearCFCert dict74Exec word_53 ms_53 cf_53 eqR_53 eqI_53 lbl_53
            else
              checkLinearDCert dict74Exec word_56 cf_56
      else
        if i < 9 then
          if i < 7 then
            checkLinearDCert dict74Exec word_87 cf_87
          else
            if i < 8 then
              checkLinearCMCert dict74Exec word_88 ms_88 cf_88 eqR_88 eqI_88 lbl_88
            else
              checkLinearDCert dict74Exec word_92 cf_92
        else
          if i < 10 then
            checkLinearCFCert dict74Exec word_95 ms_95 cf_95 eqR_95 eqI_95 lbl_95
          else
            if i < 11 then
              checkLinearDCert dict74Exec word_109 cf_109
            else
              checkLinearDCert dict74Exec word_129 cf_129
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearCFCert dict74Exec word_135 ms_135 cf_135 eqR_135 eqI_135 lbl_135
          else
            if i < 14 then
              checkLinearCFCert dict74Exec word_145 ms_145 cf_145 eqR_145 eqI_145 lbl_145
            else
              checkLinearCFCert dict74Exec word_148 ms_148 cf_148 eqR_148 eqI_148 lbl_148
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_180 ms_180 cf_180 eqR_180 eqI_180 lbl_180
          else
            if i < 17 then
              checkLinearCFCert dict74Exec word_184 ms_184 cf_184 eqR_184 eqI_184 lbl_184
            else
              checkLinearCFCert dict74Exec word_211 ms_211 cf_211 eqR_211 eqI_211 lbl_211
      else
        if i < 21 then
          if i < 19 then
            checkLinearDCert dict74Exec word_219 cf_219
          else
            if i < 20 then
              checkLinearDCert dict74Exec word_237 cf_237
            else
              checkLinearDCert dict74Exec word_246 cf_246
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_250 ms_250 cf_250 eqR_250 eqI_250 lbl_250
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_269 ms_269 cf_269 eqR_269 eqI_269 lbl_269
            else
              checkLinearCFCert dict74Exec word_274 ms_274 cf_274 eqR_274 eqI_274 lbl_274
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_300 ms_300 cf_300 eqR_300 eqI_300 lbl_300
          else
            if i < 26 then
              checkLinearCFCert dict74Exec word_304 ms_304 cf_304 eqR_304 eqI_304 lbl_304
            else
              checkLinearDCert dict74Exec word_369 cf_369
        else
          if i < 28 then
            checkLinearCFCert dict74Exec word_372 ms_372 cf_372 eqR_372 eqI_372 lbl_372
          else
            if i < 29 then
              checkLinearDCert dict74Exec word_375 cf_375
            else
              checkLinearDCert dict74Exec word_401 cf_401
      else
        if i < 33 then
          if i < 31 then
            checkLinearDCert dict74Exec word_404 cf_404
          else
            if i < 32 then
              checkLinearDCert dict74Exec word_417 cf_417
            else
              checkLinearDCert dict74Exec word_420 cf_420
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_446 ms_446 cf_446 eqR_446 eqI_446 lbl_446
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_449 ms_449 cf_449 eqR_449 eqI_449 lbl_449
            else
              checkLinearCFCert dict74Exec word_477 ms_477 cf_477 eqR_477 eqI_477 lbl_477
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_480 ms_480 cf_480 eqR_480 eqI_480 lbl_480
          else
            if i < 38 then
              checkLinearDCert dict74Exec word_483 cf_483
            else
              checkLinearCMCert dict74Exec word_488 ms_488 cf_488 eqR_488 eqI_488 lbl_488
        else
          if i < 40 then
            checkLinearDCert dict74Exec word_493 cf_493
          else
            if i < 41 then
              checkLinearCFCert dict74Exec word_507 ms_507 cf_507 eqR_507 eqI_507 lbl_507
            else
              checkLinearCFCert dict74Exec word_535 ms_535 cf_535 eqR_535 eqI_535 lbl_535
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_542 ms_542 cf_542 eqR_542 eqI_542 lbl_542
          else
            if i < 44 then
              checkLinearCFCert dict74Exec word_557 ms_557 cf_557 eqR_557 eqI_557 lbl_557
            else
              checkLinearDCert dict74Exec word_565 cf_565
        else
          if i < 47 then
            if i < 46 then
              checkLinearDCert dict74Exec word_599 cf_599
            else
              checkLinearDCert dict74Exec word_610 cf_610
          else
            if i < 48 then
              checkLinearCMCert dict74Exec word_624 ms_624 cf_624 eqR_624 eqI_624 lbl_624
            else
              checkLinearDCert dict74Exec word_628 cf_628

theorem shard01_all_ok : (List.range 49).all checkShard01 = true := by
  native_decide

theorem cert_24 : checkLinearDCert dict74Exec word_24 cf_24 = true :=
  (List.all_eq_true.mp shard01_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_31 : checkLinearCFCert dict74Exec word_31 ms_31 cf_31 eqR_31 eqI_31 lbl_31 = true :=
  (List.all_eq_true.mp shard01_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_34 : checkLinearCFCert dict74Exec word_34 ms_34 cf_34 eqR_34 eqI_34 lbl_34 = true :=
  (List.all_eq_true.mp shard01_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_37 : checkLinearDCert dict74Exec word_37 cf_37 = true :=
  (List.all_eq_true.mp shard01_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_53 : checkLinearCFCert dict74Exec word_53 ms_53 cf_53 eqR_53 eqI_53 lbl_53 = true :=
  (List.all_eq_true.mp shard01_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_56 : checkLinearDCert dict74Exec word_56 cf_56 = true :=
  (List.all_eq_true.mp shard01_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_87 : checkLinearDCert dict74Exec word_87 cf_87 = true :=
  (List.all_eq_true.mp shard01_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_88 : checkLinearCMCert dict74Exec word_88 ms_88 cf_88 eqR_88 eqI_88 lbl_88 = true :=
  (List.all_eq_true.mp shard01_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_92 : checkLinearDCert dict74Exec word_92 cf_92 = true :=
  (List.all_eq_true.mp shard01_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_95 : checkLinearCFCert dict74Exec word_95 ms_95 cf_95 eqR_95 eqI_95 lbl_95 = true :=
  (List.all_eq_true.mp shard01_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_109 : checkLinearDCert dict74Exec word_109 cf_109 = true :=
  (List.all_eq_true.mp shard01_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_129 : checkLinearDCert dict74Exec word_129 cf_129 = true :=
  (List.all_eq_true.mp shard01_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_135 : checkLinearCFCert dict74Exec word_135 ms_135 cf_135 eqR_135 eqI_135 lbl_135 = true :=
  (List.all_eq_true.mp shard01_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_145 : checkLinearCFCert dict74Exec word_145 ms_145 cf_145 eqR_145 eqI_145 lbl_145 = true :=
  (List.all_eq_true.mp shard01_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_148 : checkLinearCFCert dict74Exec word_148 ms_148 cf_148 eqR_148 eqI_148 lbl_148 = true :=
  (List.all_eq_true.mp shard01_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_180 : checkLinearCFCert dict74Exec word_180 ms_180 cf_180 eqR_180 eqI_180 lbl_180 = true :=
  (List.all_eq_true.mp shard01_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_184 : checkLinearCFCert dict74Exec word_184 ms_184 cf_184 eqR_184 eqI_184 lbl_184 = true :=
  (List.all_eq_true.mp shard01_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_211 : checkLinearCFCert dict74Exec word_211 ms_211 cf_211 eqR_211 eqI_211 lbl_211 = true :=
  (List.all_eq_true.mp shard01_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_219 : checkLinearDCert dict74Exec word_219 cf_219 = true :=
  (List.all_eq_true.mp shard01_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_237 : checkLinearDCert dict74Exec word_237 cf_237 = true :=
  (List.all_eq_true.mp shard01_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_246 : checkLinearDCert dict74Exec word_246 cf_246 = true :=
  (List.all_eq_true.mp shard01_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_250 : checkLinearCFCert dict74Exec word_250 ms_250 cf_250 eqR_250 eqI_250 lbl_250 = true :=
  (List.all_eq_true.mp shard01_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_269 : checkLinearCFCert dict74Exec word_269 ms_269 cf_269 eqR_269 eqI_269 lbl_269 = true :=
  (List.all_eq_true.mp shard01_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_274 : checkLinearCFCert dict74Exec word_274 ms_274 cf_274 eqR_274 eqI_274 lbl_274 = true :=
  (List.all_eq_true.mp shard01_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_300 : checkLinearCFCert dict74Exec word_300 ms_300 cf_300 eqR_300 eqI_300 lbl_300 = true :=
  (List.all_eq_true.mp shard01_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_304 : checkLinearCFCert dict74Exec word_304 ms_304 cf_304 eqR_304 eqI_304 lbl_304 = true :=
  (List.all_eq_true.mp shard01_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_369 : checkLinearDCert dict74Exec word_369 cf_369 = true :=
  (List.all_eq_true.mp shard01_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_372 : checkLinearCFCert dict74Exec word_372 ms_372 cf_372 eqR_372 eqI_372 lbl_372 = true :=
  (List.all_eq_true.mp shard01_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_375 : checkLinearDCert dict74Exec word_375 cf_375 = true :=
  (List.all_eq_true.mp shard01_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_401 : checkLinearDCert dict74Exec word_401 cf_401 = true :=
  (List.all_eq_true.mp shard01_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_404 : checkLinearDCert dict74Exec word_404 cf_404 = true :=
  (List.all_eq_true.mp shard01_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_417 : checkLinearDCert dict74Exec word_417 cf_417 = true :=
  (List.all_eq_true.mp shard01_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_420 : checkLinearDCert dict74Exec word_420 cf_420 = true :=
  (List.all_eq_true.mp shard01_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_446 : checkLinearCFCert dict74Exec word_446 ms_446 cf_446 eqR_446 eqI_446 lbl_446 = true :=
  (List.all_eq_true.mp shard01_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_449 : checkLinearCFCert dict74Exec word_449 ms_449 cf_449 eqR_449 eqI_449 lbl_449 = true :=
  (List.all_eq_true.mp shard01_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_477 : checkLinearCFCert dict74Exec word_477 ms_477 cf_477 eqR_477 eqI_477 lbl_477 = true :=
  (List.all_eq_true.mp shard01_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_480 : checkLinearCFCert dict74Exec word_480 ms_480 cf_480 eqR_480 eqI_480 lbl_480 = true :=
  (List.all_eq_true.mp shard01_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_483 : checkLinearDCert dict74Exec word_483 cf_483 = true :=
  (List.all_eq_true.mp shard01_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_488 : checkLinearCMCert dict74Exec word_488 ms_488 cf_488 eqR_488 eqI_488 lbl_488 = true :=
  (List.all_eq_true.mp shard01_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_493 : checkLinearDCert dict74Exec word_493 cf_493 = true :=
  (List.all_eq_true.mp shard01_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_507 : checkLinearCFCert dict74Exec word_507 ms_507 cf_507 eqR_507 eqI_507 lbl_507 = true :=
  (List.all_eq_true.mp shard01_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_535 : checkLinearCFCert dict74Exec word_535 ms_535 cf_535 eqR_535 eqI_535 lbl_535 = true :=
  (List.all_eq_true.mp shard01_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_542 : checkLinearCFCert dict74Exec word_542 ms_542 cf_542 eqR_542 eqI_542 lbl_542 = true :=
  (List.all_eq_true.mp shard01_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_557 : checkLinearCFCert dict74Exec word_557 ms_557 cf_557 eqR_557 eqI_557 lbl_557 = true :=
  (List.all_eq_true.mp shard01_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_565 : checkLinearDCert dict74Exec word_565 cf_565 = true :=
  (List.all_eq_true.mp shard01_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_599 : checkLinearDCert dict74Exec word_599 cf_599 = true :=
  (List.all_eq_true.mp shard01_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_610 : checkLinearDCert dict74Exec word_610 cf_610 = true :=
  (List.all_eq_true.mp shard01_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_624 : checkLinearCMCert dict74Exec word_624 ms_624 cf_624 eqR_624 eqI_624 lbl_624 = true :=
  (List.all_eq_true.mp shard01_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_628 : checkLinearDCert dict74Exec word_628 cf_628 = true :=
  (List.all_eq_true.mp shard01_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
