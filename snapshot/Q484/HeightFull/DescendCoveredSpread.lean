import Q484.HeightFull.DescendCoverTail
import Q484.HeightFull.ActionRankLocalizeLimit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Height.IntegralTorus Filter Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem descendCoveredSpread {K : Type} [Field K] [NumberField K]
    (extend : ActionRankMilneExtension K)
    (stage : ∀ (I J : Type) [Finite I] [Finite J] (C : AbelianVariety K)
      (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
      [GrpObj (∏ᶜ fun _ : I => C.variety)] [∀ i, IsMonHom (Pi.π (fun _ : I => C.variety) i)]
      (arrow : G ⟶ (∏ᶜ fun _ : I => C.variety)) [IsMonHom arrow]
      (c : schemeTorus K J ⟶ G) (_ : IsPullback c (lineBase _) arrow 1)
      (n : ℕ) (U : Fin n → (∏ᶜ fun _ : I => C.variety).left.Opens)
      (_ : Surjective (Sigma.desc (fun i => (U i).ι)))
      (_ : ∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι)
      (a : 𝓞 K) (_ : a ≠ 0) (R : Type) [CommRing R] [Algebra (𝓞 K) R]
      [IsLocalization.Away a R] [Algebra R K]
      (_ : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
      (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
      [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
      (d : C.variety ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom],
      let Z := ∏ᶜ fun _ : I => Y
      ∀ (V : Fin n → Z.left.Opens)
        (_ : ∀ j, (pullback.fst Z.hom (goodOpenSpec R K)) ⁻¹ᵁ V j =
          (actionRankPowerIso I d).inv.left ⁻¹ᵁ U j)
        (i : actionRankIndex K) (f : R →+* actionRankRing i)
        (_ : (actionRankIn i).comp f = algebraMap R K)
        (_ : ∀ (j : actionRankIndex K) (h : i ≤ j) (X : Over (Spec (.of (actionRankRing j))))
          (b : X.left ⟶ Z.left), b ≫ Z.hom =
            X.hom ≫ Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f)) →
          Surjective (Sigma.desc (fun r => (b ⁻¹ᵁ V r).ι))),
        ∃ (m : actionRankIndex K) (h : i ≤ m),
          letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
          ActionRankLocalStage G C.variety arrow c Z V ((actionRankTransition h).comp f)) :
    ActionRankSpread K := by
  intro I J fi fj C G gx cx gp hp arrow c ker ki tq tf ts kfp bfp hom sep qc fp qs
  intro powers binary triple n U sur sigma dom sections
  apply extend C
  intro a ha R ring alg loc ext hu Y gy cy proper smooth conn d hd
  obtain ⟨V,hV,i,f,hf,tail⟩ := descendCoverTail (I := I) a ha hu Y (actionRankPowerIso I d) U sur
  obtain ⟨m,h,done⟩ := stage I J C G arrow c ker n U sur sections a ha R hu Y d V hV i f hf tail
  letI : Algebra (actionRankRing m) K := (actionRankIn m).toAlgebra
  intro P finish
  apply done P
  intro X Y' gx' cx' gy' cy' proper' smooth' conn' ft π b hover lift hsec incl e₀ he d₀ hd₀ hproj htor hsep flat kernel
  refine finish Unit (pure ()) (fun _ => actionRankDen m) (fun _ => actionRankDen_ne m)
    (fun _ => actionRankRing m) (fun _ => actionRankIn_base m) (fun _ => X) (fun _ => Y')
    (fun _ => π) (fun _ j => (b ⁻¹ᵁ V j).toScheme) (fun _ => lift) (fun _ => incl)
    (fun _ => e₀) (fun _ => d₀) (fun _ => hproj) (fun _ => htor)
    (Eventually.of_forall (fun _ => hsep)) (Eventually.of_forall (fun _ => flat)) ?_ ?_
    (Eventually.of_forall (fun _ => kernel))
  · intro j
    apply Eventually.of_forall
    intro _
    rw [hsec]
    infer_instance
  · apply Eventually.of_forall
    intro _
    rw [show (fun j => lift j ≫ π.left) = (fun j => (b ⁻¹ᵁ V j).ι) from funext hsec]
    exact tail m h _ b hover

#print axioms descendCoveredSpread
end Q484.HeightFull
