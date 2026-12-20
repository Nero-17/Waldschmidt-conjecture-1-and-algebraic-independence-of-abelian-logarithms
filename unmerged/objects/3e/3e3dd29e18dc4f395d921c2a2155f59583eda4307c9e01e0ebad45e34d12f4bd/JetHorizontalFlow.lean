import Q484.CrystalFull.JetInitialFlow
import Q484.CrystalFull.JetTorsionCycle
import Q484.CrystalFull.JetZeroRestriction

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ G F K : Type*} [AddCommGroup G] [Field F] [CharZero F] [Field K] [CharZero K]
  [Algebra F K]

set_option maxHeartbeats 1800000 in
theorem jetHorizontalFlow (D : Derivation F K K)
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
    (dB : D B = -6*ι (jetZeroRestriction α)*B - ι (jetZeroRestriction β)*A^2/3)
    (B₀ : MvPowerSeries (Option σ) F)
    (v w : σ → MvPowerSeries (Option σ) F)
    (family : Y^2 = 4*X^3-2*C*X-B₀)
    (dC : pderiv none C = -4*α*C-3*β*B₀)
    (hv : ∀ j, pderiv none (v j) = α*v j+β*w j)
    (hw : ∀ j, pderiv none (w j) = -k*v j-α*w j)
    (jc : ∀ j, pderiv (some j) C = 0) (ja : ∀ j, pderiv (some j) α = 0)
    (jb : ∀ j, pderiv (some j) β = 0) (jk : ∀ j, pderiv (some j) k = 0)
    (jl : ∀ j, pderiv (some j) l = 0)
    (jx : ∀ j, pderiv (some j) X = Y*v j)
    (jy : ∀ j, pderiv (some j) Y = (6*X^2-C)*v j)
    (jt : ∀ j, pderiv (some j) b = X*v j+w j) :
    pderiv none X = β*Y*b - 2*β*X^2 - 2*α*X + 4*k ∧
    pderiv none Y = β*(6*X^2-C)*b - (3*α+3*β*X)*Y ∧
    pderiv none b = (β*X-α)*b-l*Y := by
  obtain ⟨he,hg,ht'⟩ := jetInitialFlow D ι inj diff X Y b C α β k l A B smooth ha hk hl
    P curve chord nz n m hn hm hc T S hT hS ht hs hx hy hb dA dB
  obtain ⟨h₁,h₂,h₃⟩ := jetDefect_propagation X Y b C B₀ α β k l v w family hk hl
    dC hv hw jc ja jb jk jl jx jy jt he hg ht'
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂,sub_eq_zero.mp h₃⟩

end Q484.CrystalFull
