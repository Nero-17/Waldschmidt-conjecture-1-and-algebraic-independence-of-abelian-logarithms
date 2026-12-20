import Q484.HeightFull.ChosenBatches
import Q484.HeightFull.TwistComplex
import Q484.Main.SelectedSequence

namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenSample {κ : Type} [Fintype κ] [DecidableEq κ]
    {seq scale q : ℕ → ℕ} {p k : ℕ} {base : κ} {h : κ → ℂ}
    {forms : ℕ → Set (κ → ℤ)} {pool : ℕ → Finset ℕ}
    (growth : Tendsto scale atTop atTop) (sample : ∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
      ConditionedAt base h (forms l) (pool l) p k (scale l) (q l))
    (R : ℕ → ℕ → ℕ → ℕ → Prop) {u v : ℕ}
    (receive : ∀ᶠ l in atTop, ∃ t b, t ≤ seq l ^ u ∧ b ≤ seq l ^ v ∧ R l (seq l) t b) :
    ∃ D : ℕ, ∀ᶠ l in atTop, ∃ m, scale l ≤ m ∧ m ≤ 2*scale l ∧
        ∃ t b, t*b+1 ≤ m^D ∧ R l m t b := by
  refine ⟨u+v+1,?_⟩
  filter_upwards [sample,receive,growth.eventually (eventually_ge_atTop 2)] with l hs hr hg
  obtain ⟨t,b,ht,hb,ok⟩ := hr
  have lo : scale l ≤ seq l := hs.1.symm ▸ hs.2.2.2.2.1
  have hi : seq l ≤ 2*scale l := hs.1.symm ▸ hs.2.2.2.2.2.1
  have htwo := hg.trans lo
  refine ⟨seq l,lo,hi,t,b,?_,ok⟩
  rw [pow_succ]
  have hp : 0 < seq l ^ (u+v) := pow_pos (by omega) _
  have := Nat.mul_le_mul_left (seq l ^ (u+v)) htwo
  have bound := Nat.mul_le_mul ht hb
  rw [← pow_add] at bound
  omega

end Q484.Height

