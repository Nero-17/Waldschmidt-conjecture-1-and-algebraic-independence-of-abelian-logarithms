import Q484.HeightFull.ActualBostCotangentTranslation
import Q484.HeightFull.ActualBostArrowLinearNormalize
import Q484.HeightFull.ActualBostArrowLinearUnique
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)

variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostCotangentActual
    (mono : ∀ j (T : Over (Spec (.of K))) (a c : T ⟶ U j),
      a ≫ σ j = c ≫ σ j → (a ≫ r j) ≫ E.projection = (c ≫ r j) ≫ E.projection → a = c)
    {W : Over (Spec (.of K))} (l : W ⟶ U false) (m : W ⟶ U true)
    (z : Γ(W.left,⊤)) (base : l ≫ σ false = m ≫ σ true)
    (xy : l ≫ r false = (m ≫ r true) * (E.kernel W (fun _ => z)).toMul)
    (d : Fin F.degree → Γ(W.left,⊤))
    (rt : l ≫ t false = (m ≫ t true) * (F.kernel W d).toMul)
    {H : Type*} [AddCommGroup H] (δ : Γ(W.left,⊤) →+ H)
    (exactness : ∀ q, δ q = 0 → ∃ h k, l.left.appTop h - m.left.appTop k = q)
    (eq : ∀ n, δ (z * (l ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n))) = δ (d n))
    (fac : ∀ (T : Over (Spec (.of K))) (a : T ⟶ U false) (c : T ⟶ U true),
      a ≫ σ false = c ≫ σ true → (a ≫ r false) ≫ E.projection = (c ≫ r true) ≫ E.projection →
      ∃ f : T ⟶ W, f ≫ l = a ∧ f ≫ m = c)
    (hd : E.degree = 1) (hr : ∀ j, t j ≫ F.projection = r j ≫ E.projection)
    (g : ∀ j, U j ⟶ actualArrowTest L A.variety) [∀ j, IsOpenImmersion (g j).left]
    (cover : ∀ z : (actualArrowTest L A.variety).left, ∃ j, z ∈ Set.range (g j).left)
    (hg : ∀ j, g j ≫ actualArrowFirst L A.variety = r j ≫ E.projection)
    (hs : ∀ j, g j ≫ actualArrowSecond L A.variety = σ j) :
    ∃! u : ActualArrowOver E F L, actualBostAll u b := by
  obtain ⟨u,hu⟩ := actualBostGlueNormalize hd
    (actualBostCotangentTranslation b σ r t mono l m z base xy d rt δ exactness eq fac hd hr g cover hg hs)
  exact ⟨u,hu,fun w hw => actualBostArrowLinearRigid E hd F w u b hw hu⟩

#print axioms actualBostCotangentActual
end Q484.HeightFull
