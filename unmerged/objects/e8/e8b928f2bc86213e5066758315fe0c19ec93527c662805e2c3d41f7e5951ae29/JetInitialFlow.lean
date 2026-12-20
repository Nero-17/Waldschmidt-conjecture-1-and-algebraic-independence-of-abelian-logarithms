import Q484.CrystalFull.JetPropagation
import Q484.CrystalFull.JetTorsionCycle
import Q484.CrystalFull.JetZeroRestriction

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ G F K : Type*} [AddCommGroup G] [Field F] [CharZero F] [Field K] [CharZero K]
  [Algebra F K]

set_option maxHeartbeats 1800000 in
theorem jetInitialFlow (D : Derivation F K K)
    (ι : PowerSeries F →+* K) (inj : Function.Injective ι)
    (diff : ∀ f, D (ι f) = ι (PowerSeries.derivative f))
    (X Y b C α β k l : MvPowerSeries (Option σ) F)
    (A B : K)
    (smooth : A^3-27*B^2 ≠ 0) (ha : 2*ι (jetZeroRestriction C) = A)
    (hk : 6*k = C*β) (hl : 2*l = β)
    (P : G → JetPoint K)
    (curve : ∀ U, U ≠ 0 → (P U).y^2 = 4*(P U).x^3-A*(P U).x-B)
    (chord : ∀ U V, U ≠ 0 → V ≠ 0 → U ≠ V → U ≠ -V →
      ∃ a, JetChord (P U) (P V) (P (U+V)) a)
    (nz : ∀ U, (2 : ℕ) • U ≠ 0 → (P U).y ≠ 0)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (hc : Nat.Coprime m n)
    (T S : G) (hT : n • T = 0) (hS : m • S = 0) (ht : T ≠ 0) (hs : S ≠ 0)
    (hx : ι (jetZeroRestriction X) = (P T).x)
    (hy : ι (jetZeroRestriction Y) = (P T).y)
    (hb : ι (jetZeroRestriction b) = (P T).b)
    (dA : D A = -4*ι (jetZeroRestriction α)*A - 6*ι (jetZeroRestriction β)*B)
    (dB : D B = -6*ι (jetZeroRestriction α)*B - ι (jetZeroRestriction β)*A^2/3) :
    let E := pderiv none X - (β*Y*b - 2*β*X^2 - 2*α*X + 4*k)
    let G' := pderiv none Y - (β*(6*X^2-C)*b - (3*α+3*β*X)*Y)
    let T' := pderiv none b - ((β*X-α)*b-l*Y)
    (∀ j, coeff (Finsupp.single none j) E = 0) ∧
    (∀ j, coeff (Finsupp.single none j) G' = 0) ∧
    (∀ j, coeff (Finsupp.single none j) T' = 0) := by
  intro E G' T'
  obtain ⟨dx,dy,db⟩ := jetTorsionCycle D A B _ _ smooth dA dB P curve chord nz
    n m hn hm hc T S hT hS ht hs
  have zero (f : MvPowerSeries (Option σ) F) (hz : ι (jetZeroRestriction f) = 0) (j : ℕ) :
      coeff (Finsupp.single none j) f = 0 := by
    rw [← jetZeroRestriction_coeff,inj (hz.trans (map_zero ι).symm),map_zero]
  have ek := congrArg ι (congrArg jetZeroRestriction hk)
  have el := congrArg ι (congrArg jetZeroRestriction hl)
  simp only [map_mul,map_ofNat] at ek el
  refine ⟨zero E ?_,zero G' ?_,zero T' ?_⟩ <;>
    simp only [E,G',T',map_add,map_sub,map_mul,map_pow,map_ofNat,
      jetZeroRestriction_pderiv,← diff,hx,hy,hb,dx,dy,db]
  · linear_combination -(2/3:K)*ek - ι (jetZeroRestriction β)*ha/3
  · linear_combination ι (jetZeroRestriction β)*(P T).b*ha/2
  · linear_combination (P T).y*el/2

end Q484.CrystalFull
