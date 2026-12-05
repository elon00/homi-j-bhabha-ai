import LeanVerify.Correctness
namespace LeanVerify
def homi_j_bhabha_aiInitReserve : ReserveState :=
  { initialized := true, authority := 7, totalSupply := 0, reserveLamports := 500 }
example : (homi_j_bhabha_aiDisburse homi_j_bhabha_aiInitReserve 7 200).isSome = true := by decide
example : homi_j_bhabha_aiDisburse homi_j_bhabha_aiInitReserve 9 200 = none := by decide
example : homi_j_bhabha_aiDisburse homi_j_bhabha_aiInitReserve 7 600 = none := by decide
end LeanVerify
