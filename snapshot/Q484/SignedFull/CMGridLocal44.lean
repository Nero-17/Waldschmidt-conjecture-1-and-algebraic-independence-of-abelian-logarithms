import Q484.SignedFull.CMGridCommon43
import Q484.Signed.SigmaBernardiNonzero

namespace Q484.Signed
open Q484.Main Q484.Readout Q484.Criterion
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance local44Prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 4000000

theorem cmGridLocal44 {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (PairIndex (Σ i, ι i))] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (m : ℕ) (d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F)
    (good : ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      ((D i).result g hg ha' h1' h3').good (m • w) (d i w))
    (safe : ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      (d i w : K) ≠ 0 ∧ bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
        ((((D i).result g hg ha' h1' h3').l : K) *
          ((D i).result g hg ha' h1' h3').q (m • w)) ≠ 0) :
    let R := fun i => (D i).result g hg ha' h1' h3'
    let Q := fun i w => (m : K) * (((R i).l : K) * (R i).q w)
    ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      Q i w ≠ 0 ∧ ‖(d i w : K) / Q i w‖ = 1 ∧
      bernardiSum (sigma_formal_chart_exists E' h1' h3').choose (Q i w) ≠ 0 ∧
      ∀ d' : F, (R i).good (m • w) d' →
        (d' : K) = (d i w : K) ∨ (d' : K) = -(d i w : K) := by
  let R := fun i => (D i).result g hg ha' h1' h3'
  dsimp only
  intro i a b w hw
  have h : (R i).good (m • w) (d i w) := good i a b w hw
  have eq : (m : K) * (((R i).l : K) * (R i).q w) =
      ((R i).l : K) * (R i).q (m • w) := by
    rw [map_nsmul, nsmul_eq_mul]
    ring
  rw [eq]
  have nz := (R i).arg_ne _ _ h
  have hn : ‖(d i w : K)‖ = ‖((R i).l : K) * (R i).q (m • w)‖ := h.2.1
  refine ⟨nz, ?_, (safe i a b w hw).2, ?_⟩
  · rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr nz)]
  · intro d' h'
    have sq : (d' : K)^2 = (d i w : K)^2 := Eq.trans h'.2.2 h.2.2.symm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp sq

#print axioms cmGridLocal44
end Q484.Signed