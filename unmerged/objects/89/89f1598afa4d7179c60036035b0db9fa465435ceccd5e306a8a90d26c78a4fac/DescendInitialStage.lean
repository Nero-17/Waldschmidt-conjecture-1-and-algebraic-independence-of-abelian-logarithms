import Q484.HeightFull.DescendLocalArrows
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Spread Q484.Height
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem descendInitialStage {K R : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra R K] (i : actionRankIndex K) (f : R →+* actionRankRing i)
    (hf : (actionRankIn i).comp f = algebraMap R K)
    {J : Type} [Finite J] {X : J → Scheme.{0}}
    [∀ r, CompactSpace (X r)] [∀ r, QuasiSeparatedSpace (X r)]
    (x : ∀ r, X r ⟶ Spec (.of R))
    [∀ r, LocallyOfFinitePresentation (x r)]
    (a : ∀ r, pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) (x r) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) (x r))
    (ha : ∀ r, a r ≫ pullback.fst _ (x r) = pullback.fst _ (x r))
    (lo : actionRankIndex K) :
    ∃ (j : actionRankIndex K) (h : i ≤ j), lo ≤ j ∧
      ∀ r, let t := Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f))
           ∃ (p : pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) (x r) ⟶ pullback t (x r))
             (d : pullback t (x r) ⟶ pullback t (x r)),
             IsPullback p (pullback.fst _ (x r)) (pullback.fst t (x r)) (descendTailBase j) ∧
             p ≫ pullback.snd t (x r) = pullback.snd _ (x r) ∧
             d ≫ pullback.fst t (x r) = pullback.fst t (x r) ∧
             p ≫ d = a r ≫ p := by
  letI := descendTailAffine i
  let t₀ : descendTailDiagram i ⟶ (Functor.const _).obj (Spec (.of R)) :=
    { app := fun d => Spec.map (CommRingCat.ofHom ((actionRankTransition
        (show i ≤ i ⊔ d.unop from le_sup_left)).comp f))
      naturality := by
        intro d e g
        change Spec.map ((descendTailRings i).map g.unop) ≫
          Spec.map (CommRingCat.ofHom ((actionRankTransition
            (show i ≤ i ⊔ e.unop from le_sup_left)).comp f)) =
          Spec.map (CommRingCat.ofHom ((actionRankTransition
            (show i ≤ i ⊔ d.unop from le_sup_left)).comp f)) ≫ 𝟙 _
        rw [Category.comp_id,← Spec.map_comp]
        apply congrArg Spec.map
        ext z
        exact DFunLike.congr_fun (actionRankTransition_comp
          (show i ≤ i ⊔ e.unop from le_sup_left)
          (sup_le_sup (le_refl i) (leOfHom g.unop))) (f z) }
  have hb (d : (actionRankIndex K)ᵒᵖ) :
      (descendTailCone i).π.app d ≫ t₀.app d = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    change Spec.map (CommRingCat.ofHom (actionRankIn (i ⊔ d.unop))) ≫
      Spec.map (CommRingCat.ofHom ((actionRankTransition
        (show i ≤ i ⊔ d.unop from le_sup_left)).comp f)) =
      Spec.map (CommRingCat.ofHom (algebraMap R K))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact (actionRankIn_transition_apply (show i ≤ i ⊔ d.unop from le_sup_left) (f z)).trans
      (DFunLike.congr_fun hf z)
  have he₀ := descendFiniteArrows (descendTailDiagram i) t₀ (descendTailCone i)
    (descendTailLimit i) (Spec.map (CommRingCat.ofHom (algebraMap R K))) hb x x a ha
  obtain ⟨k,hlo,hg⟩ := ((eventually_ge_atTop lo).and he₀).exists
  let j := i ⊔ k
  have h : i ≤ j := le_sup_left
  refine ⟨j,h,hlo.trans le_sup_right,?_⟩
  intro r t
  obtain ⟨g,hw,he⟩ := hg r
  have ht : descendTailBase j ≫ t = Spec.map (CommRingCat.ofHom (algebraMap R K)) := hb (.op k)
  let p := baseProjection (descendTailBase j) (x r) ht
  have hp : p ≫ pullback.fst t (x r) = pullback.fst _ (x r) ≫ descendTailBase j := by
    simp only [p,baseProjection,pullback.lift_fst]
  have hs : p ≫ pullback.snd t (x r) = pullback.snd _ (x r) := by
    simp only [p,baseProjection,pullback.lift_snd]
  have hc : pullback.fst t (x r) ≫ t = g ≫ x r := by rw [hw,pullback.condition]
  let d := pullback.lift (pullback.fst t (x r)) g hc
  refine ⟨p,d,?_,hs,pullback.lift_fst _ _ hc,?_⟩
  · apply IsPullback.of_right _ hp (IsPullback.of_hasPullback t (x r)).flip
    rw [hs,ht]
    exact (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) (x r)).flip
  · apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,show d ≫ pullback.fst t (x r) =
        pullback.fst t (x r) from pullback.lift_fst _ _ hc,hp,← Category.assoc,ha]
    · rw [Category.assoc,Category.assoc,hs,show d ≫ pullback.snd t (x r) = g from
        pullback.lift_snd _ _ hc]
      exact he

#print axioms descendInitialStage
end Q484.HeightFull
