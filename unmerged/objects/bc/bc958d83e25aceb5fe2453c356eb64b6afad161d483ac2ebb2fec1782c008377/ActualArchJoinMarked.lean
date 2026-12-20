import Q484.HeightFull.ActualArchJoinPrices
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

attribute [local instance] sectionAlgebra
theorem actualArchJoinMarked {K : Type} [Field K] [NumberField K]
    (M : ManyNodeVectorModel K) (g₂ g₃ : K) (u t : ∀ i, WindowLabels i → K)
    (deg : M.E.degree = 1)
    (family : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M.E M.e M.s M.c g₂)
    (Rvec : I → M.E.points) (qm : ∀ i, WindowLabels i → M.A.points)
    (hqm : ∀ i k, qm i k ≠ 0) (c : ∀ i, WindowLabels i → K) :
    ∃ C₁ C₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₀ ∧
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
    (hR : ∀ i, pv P₀ i = restrictPoints M.E.total (fieldPointArrow K F) (Rvec i))
    (hb : ∀ z i, base i z = M.E.project _ (pv z i))
    (hmark : ∀ i k, mark i k = restrictPoints M.A.variety (fieldPointArrow K F) (qm i k))
    {T : ∀ i, WindowLabels i → Type} [∀ i k, AddCommGroup (T i k)]
    (pr : ∀ i k, T i k →+ A) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
    (sec : ∀ i k, A → T i k) (hs : ∀ i k a, pr i k (sec i k a) = a)
    (lift : ∀ i k, Z →+ T i k)
    (proj : ∀ i k z, pr i k (lift i k z) = base i z)
    (hc : ∀ i k, (markedCoordinate (pr i k) (κ i k) (sec i k) (hs i k) (lift i k P₀) : F) = algebraMap K F (c i k))
    (D : SigmaExtension A F)
    (hμ : ∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
      change pr i k _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ a b (mark i k))
    (τsrc : F →+* ℂ) (S : ℂ → ℂ) (log₀ : A → ℂ)
    (source : MarkedArchSigmaData τsrc (algebraMap K F g₂)
      (fun b => markedX (φ b)) (fun b => markedY (φ b)) S log₀)
    (realize : ∀ a b d, τsrc ((D.μ a b d).toMul : F) = sigmaMultiply S (log₀ a) (log₀ b) (log₀ d))
    (pole : ℕ), 1 ≤ pole →
    (∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) →
    let vec := ManyNodeVectorModel.vector M M β β pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A) (b : Fin 2 → A) =>
      hpMarkedTor pr κ sec hs (fun i j => lift i j) r z (fun _ => b)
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
  let anchors := fun (σ : K →ₐ[ℚ] ℂ) (i : I) => letI := σ.toRingHom.toAlgebra; M.archAnchor (family σ) (Rvec i) (qm i) (hqm i)
  choose Dm Lm Hm _ _ _ run using fun a : (K →ₐ[ℚ] ℂ) × I =>
    (src a.1).marked M (anchors a.1 a.2) (fun k => a.1 (c a.2 k)) (fun k => a.1 (-2*u a.2 k/t a.2 k))
  let p := fun a => max (max (Dm a) (Lm a)) (Hm a)
  obtain ⟨B,hB⟩ := (Set.finite_range p).bddAbove
  let C := max 1 B
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨U,C₁,C₀,hU,h₁,h₀,price⟩ := actualArchJoinPrices M g₂ g₃ u t deg family C C (zero_le_one.trans hC) hC
  refine ⟨C₁,C₀,h₁,h₀,?_⟩
  intro F Z _ _ _ _ N _ P₀ A β base φ inj compat mark hn hu ht pv hR hb hmark T _ pr κ sec hs lift proj hc D hμ τsrc S log₀ source realize pole hp hj vec tor
  refine price P₀ β base φ inj compat mark hn hu ht pv tor pole hp hj ?_
  intro w i
  let σ := (w.embedding.comp (algebraMap K F)).toRatAlgHom
  letI : Algebra K ℂ := σ.toRingHom.toAlgebra
  let τ : F →ₐ[K] ℂ := { w.embedding with commutes' := fun _ => rfl }
  let emb := M.archEmbed (family σ) g₃ φ inj compat deg τ
  obtain ⟨lg,law,⟨target⟩⟩ := markedArchSigmaTarget M.E M.e M.s M.c g₂ g₃ (family σ) φ inj compat τ
  have real := markedArchSigmaTransfer D source target realize
  have spec := M.archAnchor_spec (family σ) (Rvec i) (qm i) (hqm i) g₃ φ inj compat deg τ
  have bd : p (σ,i) ≤ C := (hB (Set.mem_range_self (σ,i))).trans (le_max_right _ _)
  obtain ⟨hCL,hH⟩ := max_le_iff.mp bd
  let πv : Z →+ M.E.ambientPoints F := (Pi.evalAddMonoidHom _ i).comp pv
  let R := ZMod N × Z × (Fin 2 → A) × (Fin 2 → A)
  let valid := fun r : R => N • r.2.1 = r.1.val • P₀ ∧ (∀ j, N • r.2.2.1 j = 0) ∧ (∀ j, N • r.2.2.2 j = 0)
  refine ArchRowGrid.mono (run (σ,i) emb β D emb.emb lg law real (AddMonoidHom.id A) (mark i) (T i)
    (pr i) (lift i) (κ i) (sec i) (hs i) P₀
    (fun k => gridParameter (markedShort g₂ g₃) (φ (mark i k))) πv (base i)
    (fun z => hb z i) (proj i) (hμ i) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
    valid (fun r => r.1) (fun r => r.2.1) (fun _ h => h.1))
    ((max_le_iff.mp hCL).1.trans hU) ((max_le_iff.mp hCL).2.trans hU) hH
  · intro k
    rw [hb,hR]
    exact spec.1 k
  · intro k
    rw [hc]
    rfl
  · intro k
    change w.embedding _ = w.embedding (algebraMap K F (-2*u i k/t i k))
    apply congrArg w.embedding
    rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,← hu,← ht]
    cases φ (mark i k) <;> rfl
  · intro k
    rw [hmark]
    exact spec.2.1 k
  · change emb.mapV (pv P₀ i) = _
    rw [hR]
    exact spec.2.2
#print axioms actualArchJoinMarked
end Q484.JointCrystal

