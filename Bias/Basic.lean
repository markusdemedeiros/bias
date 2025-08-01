import SampCert
import Mathlib

noncomputable section

open SLang

/- Coin Bias -/
variable (β : ENNReal) (Hβl : 0 < β) (Hβu : β < 1)

def BiasedCoin : SLang Bool
| true  => β
| false => (1 - β)

def FairCoinBody : SLang (Bool × Bool) := do return (← BiasedCoin β, ← BiasedCoin β)
def FairCoinCond : Bool × Bool → Bool := (fun x => x.1 != x.2)
def FairCoin : SLang Bool := probUntil (FairCoinBody β) FairCoinCond >>= (return ·.1)

theorem fairCoin_fair : FairCoin β = BiasedCoin (1/2) := by
  refine SLang.ext (fun r => ?_)
  simp only [BiasedCoin, FairCoin, bind, pure, bind_apply]
  have H1 : ∑' (b : Bool), FairCoinBody β (false, b) = (1 - β) := by
    simp [tsum_bool, FairCoinBody, BiasedCoin]
    rw [← mul_add]
    rw [tsub_add_eq_max]
    rw [max_eq_left (le_of_lt Hβu)]
    rw [mul_one]
  have H2 : ∑' (b : Bool), FairCoinBody β (true, b) = β := by
    simp [tsum_bool, FairCoinBody, BiasedCoin]
    rw [← mul_add]
    rw [tsub_add_eq_max]
    rw [max_eq_left (le_of_lt Hβu)]
    rw [mul_one]
  have Hnorm : ∑' (x : Bool × Bool), FairCoinBody β x = 1 := by
    rw [ENNReal.tsum_prod', tsum_bool]
    rw [H1, H2]
    rw [tsub_add_cancel_iff_le]
    exact le_of_lt Hβu
  have He : FairCoinBody β (true, false) = FairCoinBody β (false, true) := by
    simp [FairCoinBody, tsum_bool]
    exact mul_comm _ _
  have Hdenom : (∑' (x : Bool × Bool), if FairCoinCond x = true then FairCoinBody β x else 0) =
                (2 * FairCoinBody β (true, false)) := by
    rw [ENNReal.tsum_prod', tsum_bool]
    simp [FairCoinCond]
    rw [tsum_bool, tsum_bool]
    simp
    rw [He]
    exact Eq.symm (two_mul (FairCoinBody β (false, true)))
  conv =>
    enter [1, 1, a]
    rw [probUntil_apply_norm (norm := Hnorm)]
  rw [ENNReal.tsum_prod', tsum_bool, tsum_bool, tsum_bool]

  rw [Hdenom]
  simp [FairCoinCond, He]
  obtain H : ((FairCoinBody β (false, true))⁻¹ * FairCoinBody β (false, true)) = 1 := by
    apply ENNReal.inv_mul_cancel
    · simp [FairCoinBody, BiasedCoin]
      refine ⟨?_, ?_⟩
      · rw [tsub_eq_zero_iff_le]
        exact not_le_of_gt Hβu
      · exact pos_iff_ne_zero.mp Hβl
    · simp only [FairCoinBody, BiasedCoin, Bind.bind, probBind]
      simp [tsum_bool]
      apply ENNReal.mul_ne_top
      · aesop
      · aesop
  cases r <;> simp [Hdenom] <;>
    rw [ENNReal.mul_inv (.inl <| Ne.symm (NeZero.ne' 2)) (.inl ENNReal.two_ne_top)] <;>
    rw [mul_comm, CanonicallyOrderedCommSemiring.mul_assoc, H] <;>
    simp
