import LeanVerify.Invariants
namespace LeanVerify
theorem homi_j_bhabha_ai_curve_price_nonzero (supply : Nat) :
    homi_j_bhabha_aiCurvePrice supply > 0 := by
  unfold homi_j_bhabha_aiCurvePrice homi_j_bhabha_aiInitialPrice
  omega

theorem homi_j_bhabha_ai_unauthorized_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hAuth : caller != st.authority) : homi_j_bhabha_aiDisburse st caller amt = none := by
  simp [homi_j_bhabha_aiDisburse, hAuth]

theorem homi_j_bhabha_ai_over_reserve_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hOver : amt > st.reserveLamports) : homi_j_bhabha_aiDisburse st caller amt = none := by
  unfold homi_j_bhabha_aiDisburse
  have hCmp : decide (amt > st.reserveLamports) = true := decide_eq_true hOver
  rw [hCmp]
  simp
end LeanVerify
