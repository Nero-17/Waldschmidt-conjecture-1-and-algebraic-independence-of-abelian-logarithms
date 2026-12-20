import Q484.MixedSlots.ThreeGridBeta
import Q484.CrystalFull.JetModelSlopePeriod
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull
open scoped PeriodPair
set_option maxHeartbeats 1000000
variable {G F : Type} [AddCommGroup G] [Field F] {N : ℕ}

theorem threeGridBetaRead (card : Nat.card {P : G // N • P = 0} = N^2)
    (pos : 0 < N) (X Y : G → F) (T : G) (ht : N • T = 0) (nt : T ≠ 0)
    (sep : ∀ P, N • P = 0 → P ≠ 0 → P ≠ T → P ≠ -T → X P ≠ X T) :
    ∃ β : F, ∀ (φ : F →+* ℂ) (L : PeriodPair)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w)
    (z : G → ℂ) (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ v : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u+v.val) = tracePeriodZeta L u + η v)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice)
    (coords : ∀ P, N • P = 0 → P ≠ 0 →
      ℘[L] (z P) = φ (X P) ∧ ℘'[L] (z P) = φ (Y P))
    (v : L.lattice.toAddSubgroup), v.val = N • z T →
      φ β = η v / N - tracePeriodZeta L (z T) := by
  obtain ⟨R,_,_,h⟩ := threeGridBeta card pos X Y T ht nt
  refine ⟨(∑ j ∈ Finset.range N, (Y (R+j • T)-Y T)/(2*(X (R+j • T)-X T)))/(N:F),?_⟩
  intro φ L secant z η shift add mem coords v hv
  obtain ⟨t,htors,period⟩ := trace_period_vector N pos L.lattice.toAddSubgroup η z add
  obtain ⟨a,ha,he⟩ := htors T ht
  have eq : a = v := Subtype.ext (ha.trans hv.symm)
  rw [eq] at he
  rw [← he,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
  refine h φ (fun P => t P - tracePeriodZeta L (z P)) ?_
  intro P hp np ne nn
  obtain ⟨u,hu,hw⟩ := period P T hp ht
  have nz : P + T ≠ 0 := fun e => nn (eq_neg_of_add_eq_zero_left e)
  have hζ := shift _ (mem _ (by rw [nsmul_add,hp,ht,zero_add] : N • (P+T) = 0) nz) u
  rw [← hu] at hζ
  have hm : ℘[L] (z P) ≠ ℘[L] (z T) := by
    rw [(coords P hp np).1,(coords T ht nt).1]
    exact φ.injective.ne (sep P hp np ne nn)
  have hs := jetModelSlope_zeta L secant _ _ (mem P hp np) (mem T ht nt) hm
  rw [(coords P hp np).1,(coords T ht nt).1,(coords P hp np).2,(coords T ht nt).2] at hs
  rw [← hs]
  linear_combination hζ - hw

#print axioms threeGridBetaRead
end Q484.ChartPhysical
