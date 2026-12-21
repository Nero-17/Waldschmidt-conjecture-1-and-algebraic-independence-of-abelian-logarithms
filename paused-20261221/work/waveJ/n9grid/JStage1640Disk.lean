import Q484.ReceivingFull.MixedDisk
import JStage1630Rows
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Division Q484.AddGauss Q484.Readout Q484.Geometry Q484.Local Q484.Main
open Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Arch Q484.Spread
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem completeGridDisk1640 (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [NumberField K] [Fintype I] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (a : E.parameters (Fin n)) (hc : E.goodParameters a) (good : chartGood a)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord a ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord a ∘ e) 0)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U)
    (haff : IsAffineOpen C.U) (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin n → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → e (x + y) = e x + e y) ∧
      jetControl E a good e C H δ ∧
    ∃ W ∈ 𝓝 (0 : Fin n → L), ∀ v : Fin n → L,
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ W) →
      ∀ (N : ℕ) [NeZero N], ¬ p ∣ N →
      ∀ {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] L)
        (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
        (r : FullGrid (Fin n) N) (b : Fin n → ZMod N),
        receivingPoints E σ (gridBlock Q label r none) =
          receivingPoints E σ (label b) + e (((r.1.val : L) / N) • v) →
        inChart ((projectAmbient E L (receivingPoints E σ (label b))).toMul.left ≫ f) i →
        (∀ j, inChart ((projectAmbient E L
          (receivingPoints E σ (label (r.2.2 j)))).toMul.left ≫ f) i) →
        rowBound E C.U C.coord H (receivingPoints E σ (label b)) ∧
        ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label r j)) := by
  obtain ⟨H,δ,hH,hδ,hle,add,ctrl,W,hW,V,hV',small⟩ :=
    mixed_disk p L E a hc good e he he0 ha hd han f hf i C hV haff gen cor dense hexp
  refine ⟨H,δ,hH,hδ,hle,add,ctrl,W,hW,?_⟩
  intro v hv N inst prime F field alg σ Q label r b marked chart extra
  have disk := (small v (fun t : Empty => t.elim) hv (fun t => t.elim)).2 N prime
  have torsion (u : Fin n → ZMod N) : N • receivingPoints E σ (label u) = 0 := by
    rw [← map_nsmul, kummer_label_torsion, map_zero]
  have base := disk _ (torsion b) chart
  refine ⟨?_,?_⟩
  · simpa only [zero_smul,he0,add_zero] using base 0 (by simp)
  intro j
  cases j with
  | some j =>
    change rowBound E C.U C.coord H (receivingPoints E σ (label (r.2.2 j)))
    simpa only [zero_smul,he0,add_zero] using disk _ (torsion (r.2.2 j)) (extra j) 0 (by simp)
  | none =>
    rw [marked]
    apply base
    have hu : ‖(N : L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr prime)
    rw [norm_div, hu, div_one]
    exact (local_norm p L).2.2.2 r.1.val
end Q484.ReceivingFull
