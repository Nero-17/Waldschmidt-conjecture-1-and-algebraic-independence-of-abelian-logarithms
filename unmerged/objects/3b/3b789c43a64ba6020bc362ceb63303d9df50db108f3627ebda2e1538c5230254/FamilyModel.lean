import Q484.CMGrid25.ModelFrame
import Q484.CMGrid25.Empty
import Q484.CMGrid25.ModelPhysical
import Q484.Signed.CMResidual
import Q484.Eight3.PhysicalFrame

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmFamilyModelPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 8000000 in
def CMPhysicalModelSupply {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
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
    : Prop :=
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∀ m : ℕ, 0 < m →
      ∀ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) →
        let P := fun a : Σ i, ι i => (D a.1).isog.φ
          (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
        let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
        ∀ S : (Σ i, ι i) → Fˣ, ∀ A y : PairIndex (Σ i, ι i) → Fˣ,
          (∀ a, ((S a : F) : K) = cmFibreS E' (P a)) →
          (∀ i (a c : ι i), (A ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)) : F) =
            d i (v i a + v i c)) →
          (∀ e, e.val.1.1 ≠ e.val.2.1 → ((A e : F) : K) = cmFibreS E' (P e.val.1 + P e.val.2)) →
          (∀ e, ((y e : F) : K) = cmFibreS E' (P e.val.2) * ((A e : F) : K) /
            ((d e.val.1.1 (v e.val.1.1 e.val.1.2) : K) * (d e.val.2.1 (v e.val.2.1 e.val.2.2) : K))) →
          ∀ B : IntermediateField ℚ K, NumberField B → E'.a₂ ∈ B →
          ∀ (V : WeierstrassCurve.Affine B) (eq : V.baseChange K = E'.toAffine)
            (T : (Σ i, ι i) → V.Point), V.IsElliptic →
            (∀ j, (eq ▸ weierstrassBasePoint V K (T j) : E'.toAffine.Point) = P j) →
          ∀ (sB dB : (Σ i, ι i) → Bˣ) (aB yB : PairIndex (Σ i, ι i) → Bˣ),
            (∀ a, ((sB a : B) : K) = ((S a : F) : K)) →
            (∀ a, ((dB a : B) : K) = (d a.1 (v a.1 a.2) : K)) →
            (∀ e, ((aB e : B) : K) = ((A e : F) : K)) →
            (∀ e, ((yB e : B) : K) = ((y e : F) : K)) →
            (∀ a : Σ i, ι i, d a.1 (v a.1 a.2) ≠ 0) →
            (∀ e, yB e * (dB e.val.1 * dB e.val.2) = sB e.val.2 * aB e) →
          ∃ (chi : (Σ i, ι i) → K) (U : Matrix (Fin 2) (Fin 2) ℂ) (e n : ℂ) (u : (Σ i, ι i) → ℂ × ℂ) (z : PairIndex (Σ i, ι i) → ℂ), n ≠ 0 ∧ U.det ≠ 0 ∧
            CMResiduals (fun e : PairIndex (Σ i, ι i) => e.val.1)
              (fun e => e.val.2) e n U u z
              (projectMarks (cmReceivingFrame g
                (bernardiSum (sigma_formal_chart_exists E' h1' h3').choose) Q chi
                (fun a => ((S a : F) : K)) (fun a => (d a.1 (v a.1 a.2) : K))
                (fun e => ((A e : F) : K)) (E'.a₂ / 3)))

set_option maxHeartbeats 8000000 in
theorem cm_family_model_grids {I : Type} {ι : I → Type}
    [∀ i, Fintype (ι i)]
    [∀ s : Finset I, LinearOrder (Σ i : ↥s, ι i.val)]
    [∀ s : Finset I, Fintype (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))]
    [∀ s : Finset I, DecidableEq (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))]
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
    (frame : ∀ s : Finset I, ((Σ i : ↥s, ι i.val) → K) →
      MarkIndex (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)) → K)
    (physical : ∀ s : Finset I, IsPhysicalCMFrame (fun i : ↥s => W i.val) p K F E'
      (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val) (frame s))
    (supply : ∀ s : Finset I, Nonempty (Σ i : ↥s, ι i.val) →
      CMPhysicalModelSupply (fun i : ↥s => W i.val) p K F E'
        (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val)) :
    ∀ s : Finset I, ∃ chi U, HasMarkedGrids U (frame s chi) := by
  intro s
  cases isEmpty_or_nonempty (Σ i : ↥s, ι i.val) with
  | inl h =>
    letI := h
    exact cm_empty_pair_grids (frame s)
  | inr h =>
    letI : Nonempty (↥s) := ⟨h.some.1⟩
    exact cm_model_residual_grids (fun i : ↥s => W i.val) p K F E'
      (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val) (frame s)
      (physical s) (supply s h)

end Q484.Signed
