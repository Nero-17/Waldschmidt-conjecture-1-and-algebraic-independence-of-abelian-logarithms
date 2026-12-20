import Q484.SingleCrystal.ChainNodeArchGridsFamily
import Q484.SingleCrystal.ChainNodeArchPrices
import Q484.SingleCrystal.ChainNodeArchGridsAnchor
import Q484.SingleCrystal.ChainNodeCommonArchTransfer
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype


open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000

theorem actualArchJoinPrices {K : Type} [Field K] [NumberField K]
    (M : ManyNodeVectorModel K) (g₂ g₃ : K) (u t : ∀ i, WindowLabels i → K)
    (deg : M.E.degree = 1)
    (family : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M.E M.e M.s M.c g₂)
    (C H : ℝ) (hc : 0 ≤ C) (hh : 1 ≤ H) :
    ∃ U C₁ C₀ : ℝ, C ≤ U ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [AddCommGroup Z]
    {N : ℕ} [NeZero N] (P₀ : Z),
    let A := M.A.pointsOver F
    ∀ (β : killedBy N A ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A)
    (φ : A →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (mark : ∀ i, WindowLabels i → A)
    (hn : ∀ i j, (2:ℕ) • φ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ (mark i j)) = algebraMap K F (t i j))
    (pv : Z →+ (I → M.E.ambientPoints F))
    (tor : ZMod N → Z → (Fin 2 → A) → (Fin 2 → A) → ∀ i, Labels WindowLabels i → F),
    let vec := ManyNodeVectorModel.vector M M β β pv
    ∀
    (pole : ℕ), 1 ≤ pole →
    (∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) →
    let R := ZMod N × Z × (Fin 2 → A) × (Fin 2 → A)
    let valid := fun r : R => N • r.2.1 = r.1.val • P₀ ∧ (∀ j, N • r.2.2.1 j = 0) ∧ (∀ j, N • r.2.2.2 j = 0)
    let V := fun r : R => vec r.1 r.2.1 r.2.2.1 r.2.2.2
    let Y := fun (r : R) (i : I) (j : upperMarks i) =>
      gridParameter (markedShort g₂ g₃) (φ (mark i j)) *
        tor r.1 r.2.1 r.2.2.1 r.2.2.2 (.inl i) j
    (∀ w : InfinitePlace F, ∀ i : I, ArchRowGrid w.embedding β (fun y => markedX (φ y))
      (mark i) valid (fun r => base i r.2.1) (fun r => V r (.inl i)) (fun r => Y r i)
      U U H (Fintype.card (Option (Bool × upperMarks i)))) →
    ∃ (marked : InfinitePlace F → I → A → Prop)
      (moving : InfinitePlace F → Fin 2 → A → Prop)
      (fixedArch : InfinitePlace F → Fin 2 → A → Prop),
    (∀ w i (x : A) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, marked w i (x + (β.symm (e a)).val)) ∧
    (∀ w j (x : A) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, moving w j (x + (β.symm (e a)).val)) ∧
    (∀ w j (x : A) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, fixedArch w j (x + (β.symm (e a)).val)) ∧
    ∀ (w : InfinitePlace F) (r : ZMod N) z (a : Fin 2 → A) (b : Fin 2 → A),
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • b j = 0) →
      (∀ i, marked w i (base i z)) → (∀ j, moving w j (b j)) → (∀ j, fixedArch w j (a j)) →
      let ok := manyNodeDoubleGood (fun z i => base i z) mark r z a b
      let u := gridPhysical (J:=Labels WindowLabels) (L:=F) (markedShort g₂ g₃) r.val N (fun i => φ (combined (fun i => base i z) (fun _ => b) i))
        (fun i j => φ (marks mark i j)) (manyNodeMarkedVector (vec r z a b)) (tor r z a b)
      let v := gridPhysical (J:=NoLabels) (L:=F) (markedShort g₂ g₃) r.val N (fun i => φ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j)
      (∀ i, ‖w.embedding (ratio (point ok u) i)‖ ≤ Real.exp (C₁*(1+Real.log N))) ∧
      (∀ i, ‖w.embedding (ratio (point ok v) i)‖ ≤ Real.exp (C₀*(1+Real.log N))) := by
  classical
  let src := fun σ : K →ₐ[ℚ] ℂ => letI := σ.toRingHom.toAlgebra; M.archSource (family σ)
  choose D L _ _ run using fun σ => (src σ).pure M
  obtain ⟨B,hB⟩ := (Set.finite_range (fun σ => max (D σ) (L σ))).bddAbove
  let U := max C B
  have hU : 0 ≤ U := hc.trans (le_max_left _ _)
  obtain ⟨C₁,C₀,h₁,h₀,price⟩ := chainNodeArchPrices (I:=I) (fun _ => g₂) (fun _ => g₃) u t U U H hU hU hh
  refine ⟨U,C₁,C₀,le_max_left _ _,h₁,h₀,?_⟩
  intro F Z _ _ _ _ N _ P₀ A β base φ inj compat mark hn hu ht pv tor vec pole hp hj R valid V Y hm
  refine price P₀ β β base φ φ inj inj mark hn hu ht vec tor pole hp hj hm ?_ ?_
  · intro w j
    let σ := (w.embedding.comp (algebraMap K F)).toRatAlgHom
    letI : Algebra K ℂ := σ.toRingHom.toAlgebra
    let τ : F →ₐ[K] ℂ := { w.embedding with commutes' := fun _ => rfl }
    have hu' : max (D σ) (L σ) ≤ U := (hB (Set.mem_range_self σ)).trans (le_max_right _ _)
    exact (run σ (M.archEmbed (family σ) g₃ φ inj compat deg τ) β valid
      (fun r => r.2.2.2 j) (fun _ h => h.2.2 j)).mono (max_le_iff.mp hu').1 (max_le_iff.mp hu').2 le_rfl
  · intro w j
    let σ := (w.embedding.comp (algebraMap K F)).toRatAlgHom
    letI : Algebra K ℂ := σ.toRingHom.toAlgebra
    let τ : F →ₐ[K] ℂ := { w.embedding with commutes' := fun _ => rfl }
    have hu' : max (D σ) (L σ) ≤ U := (hB (Set.mem_range_self σ)).trans (le_max_right _ _)
    exact (run σ (M.archEmbed (family σ) g₃ φ inj compat deg τ) β valid
      (fun r => r.2.2.1 j) (fun _ h => h.2.1 j)).mono (max_le_iff.mp hu').1 (max_le_iff.mp hu').2 le_rfl
#print axioms actualArchJoinPrices
end Q484.JointCrystal
