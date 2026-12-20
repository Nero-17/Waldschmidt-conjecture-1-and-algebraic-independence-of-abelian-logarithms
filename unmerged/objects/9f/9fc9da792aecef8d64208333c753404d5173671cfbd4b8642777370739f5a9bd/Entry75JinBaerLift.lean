import Q484.JointCrystal.Entry75JinBaerActual
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
attribute [local instance] curve_multiply_hom
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {L : Type} [Field L]

theorem entry75JinLiftHom {X Y Z W B : Over (Spec (.of L))}
    [GrpObj X] [GrpObj Y] [GrpObj Z] [GrpObj W]
    {u : W ⟶ Y} {v : W ⟶ Z} [IsMonHom u] [IsMonHom v]
    {p : Y ⟶ B} {q : Z ⟶ B} (sq : IsPullback u v p q)
    (a : X ⟶ Y) (b : X ⟶ Z) [IsMonHom a] [IsMonHom b] (e : a ≫ p = b ≫ q) :
    IsMonHom (sq.lift a b e) := by
  apply isMonHom_of_additive
  intro U x y
  let l := sq.lift a b e
  change (x.toMul * y.toMul) ≫ l = (x.toMul ≫ l) * (y.toMul ≫ l)
  have h₁ : l ≫ u = a := sq.lift_fst _ _ _
  have h₂ : l ≫ v = b := sq.lift_snd _ _ _
  apply sq.hom_ext
  · rw [Category.assoc,h₁,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,h₁]
  · rw [Category.assoc,h₂,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,h₂]

variable {T H H₀ : Over (Spec (.of L))}
  [GrpObj T] [GrpObj H] [GrpObj H₀] [IsCommMonObj H₀]

theorem entry75JinBaerLift {D : Type} [AddCommGroup D]
    {G₀ G X Y : Over (Spec (.of L))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj G] [IsCommMonObj G] [IsCommMonObj H] [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L) (N : ℕ)
    (p₀ : G₀ ⟶ A.variety) (q₀ : H₀ ⟶ A.variety) [IsMonHom p₀] [IsMonHom q₀]
    (w₁ : G ⟶ G₀) (p : G ⟶ A.variety) [IsMonHom w₁] [IsMonHom p]
    (w₂ : H ⟶ H₀) (q : H ⟶ A.variety) [IsMonHom w₂] [IsMonHom q]
    (pg : IsPullback w₁ p p₀ (A.multiplication (N : ℤ)))
    (ph : IsPullback w₂ q q₀ (A.multiplication (N : ℤ)))
    (hp : curveHasSections p₀) (hq : curveHasSections q₀)
    (a₀ : T ⟶ G₀) (b₀ : T ⟶ H₀) [IsMonHom a₀] [Mono b₀] [IsMonHom b₀]
    (za : a₀ ≫ p₀ = 1) (zb : b₀ ≫ q₀ = 1)
    (ka : ∀ U (z : U ⟶ G₀), z ≫ p₀ = 1 → ∃ t, t ≫ a₀ = z)
    (kb : ∀ U (z : U ⟶ H₀), z ≫ q₀ = 1 → ∃ t, t ≫ b₀ = z)
    (sectionMap : A.variety ⟶ H₀) [IsMonHom sectionMap]
    (hs : sectionMap ≫ q₀ = A.multiplication (N : ℤ))
    (u : X ⟶ G) (v : X ⟶ H) [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p q)
    (j : T ⟶ Y) [Mono j] [IsMonHom j] (r : Y ⟶ A.variety) [IsMonHom r]
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ t, t ≫ j = z)
    (zero : j ≫ r = 1)
    {X₀ B R₀ R : Over (Spec (.of L))}
    [GrpObj X₀] [GrpObj B] [GrpObj R₀] [IsCommMonObj R₀] [GrpObj R] [IsCommMonObj R]
    (u₀ : X₀ ⟶ G₀) (v₀ : X₀ ⟶ H₀) [IsMonHom u₀] [IsMonHom v₀]
    (orig : IsPullback u₀ v₀ p₀ q₀)
    (quot : X₀ ⟶ B) [IsMonHom quot] (π : B ⟶ A.variety) (torusInc : T ⟶ B)
    (baseQ : quot ≫ π = u₀ ≫ p₀)
    (kernelQ : ∀ inc : T ⨯ T ⟶ X₀, inc ≫ u₀ = prod.fst ≫ a₀ →
      inc ≫ v₀ = prod.snd ≫ b₀ → inc ≫ quot = (prod.fst * prod.snd) ≫ torusInc)
    (pR : R₀ ⟶ A.variety) [IsMonHom pR] (i₀ : T ⟶ R₀) [IsMonHom i₀]
    (milne : B ≅ R₀) [IsMonHom milne.hom]
    (mb : milne.hom ≫ pR = π) (mk : torusInc ≫ milne.hom = i₀)
    (w : R ⟶ R₀) (rR : R ⟶ A.variety) [IsMonHom w] [IsMonHom rR]
    (pr : IsPullback w rR pR (A.multiplication (N : ℤ)))
    (hpR : curveHasSections pR)
    (kr : ∀ U (z : U ⟶ R₀), z ≫ pR = 1 → ∃ t, t ≫ i₀ = z)
    (a : T ⟶ G) (ha : a ≫ w₁ = a₀) (ha' : a ≫ p = 1)
    (i : T ⟶ R) (hi : i ≫ w = i₀) (hi' : i ≫ rR = 1)
    (eG : G ≅ Y) (eR : R ≅ Y) (eg : eG.hom ≫ r = p) (er : eR.hom ≫ r = rR)
    (sg : ∀ U (x : U ⟶ G) (t : U ⟶ T),
      (x * (t ≫ a)) ≫ eG.hom = (x ≫ eG.hom) * (t ≫ j))
    (sr : ∀ U (x : U ⟶ R) (t : U ⟶ T),
      (x * (t ≫ i)) ≫ eR.hom = (x ≫ eR.hom) * (t ≫ j))
    (ng : (1 : fieldSource L ⟶ G) ≫ eG.hom = 1)
    (nr : (1 : fieldSource L ⟶ R) ≫ eR.hom = 1)
    (read : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D) :
    ∃ (wX : X ⟶ X₀) (lift : X ⟶ R),
      wX ≫ u₀ = u ≫ w₁ ∧ wX ≫ v₀ = v ≫ w₂ ∧
      lift ≫ w = wX ≫ quot ≫ milne.hom ∧ lift ≫ rR = u ≫ p ∧
      IsMonHom (lift ≫ eR.hom) ∧ IsMonHom eG.hom ∧
    ∃ δ : H ⟶ T, IsMonHom δ ∧ δ ≫ b₀ = w₂ / (q ≫ sectionMap) ∧
      ∃ C : CurveBaerDiagram L D,
      ∀ (x : Over.mk (fieldSpecMap L L) ⟶ G) (y : Over.mk (fieldSpecMap L L) ⟶ H)
        (eq : x ≫ p = y ≫ q),
        C.Evaluates (read (Additive.ofMul (sq.lift x y eq ≫ lift ≫ eR.hom)))
          (read (Additive.ofMul (x ≫ eG.hom))) (read (Additive.ofMul (y ≫ δ ≫ j))) := by
  letI := (curve_rigid_pull A N p₀ r w₁ p pg hp a₀ a j ka ha ha' dst eG eg sg ng).1
  letI := (curve_rigid_pull A N pR r w rR pr hpR i₀ i j kr hi hi' dst eR er sr nr).1
  have gh : a ≫ eG.hom = j := by
    simpa only [Category.id_comp,one_mul,MonObj.one_comp] using sg T 1 (𝟙 T)
  have rh : i ≫ eR.hom = j := by
    simpa only [Category.id_comp,one_mul,MonObj.one_comp] using sr T 1 (𝟙 T)
  have eqX : (u ≫ w₁) ≫ p₀ = (v ≫ w₂) ≫ q₀ := by
    rw [Category.assoc,Category.assoc,pg.w,ph.w,← Category.assoc,sq.w,Category.assoc]
  let wX := orig.lift (u ≫ w₁) (v ≫ w₂) eqX
  letI : IsMonHom wX := entry75JinLiftHom orig _ _ eqX
  have h₁ : wX ≫ u₀ = u ≫ w₁ := orig.lift_fst _ _ _
  have h₂ : wX ≫ v₀ = v ≫ w₂ := orig.lift_snd _ _ _
  let F := quot ≫ milne.hom
  have hf : (wX ≫ F) ≫ pR = (u ≫ p) ≫ A.multiplication (N : ℤ) := by
    dsimp only [F]
    rw [Category.assoc,Category.assoc,mb,baseQ,← Category.assoc,h₁,Category.assoc,pg.w,Category.assoc]
  let lift := pr.lift (wX ≫ F) (u ≫ p) hf
  letI : IsMonHom F := by unfold F; infer_instance
  letI : IsMonHom lift := entry75JinLiftHom pr _ _ hf
  have hl : lift ≫ w = wX ≫ F := pr.lift_fst _ _ _
  have hb : lift ≫ rR = u ≫ p := pr.lift_snd _ _ _
  obtain ⟨inc,hU,hV⟩ := curve_fibre_inclusion p₀ q₀ u₀ v₀ orig a₀ b₀ za zb
  have hF : inc ≫ F = (prod.fst * prod.snd) ≫ i₀ := by
    rw [show F = quot ≫ milne.hom from rfl,← Category.assoc,kernelQ inc hU hV,Category.assoc,mk]
  refine ⟨wX,lift,h₁,h₂,hl,hb,inferInstance,inferInstance,?_⟩
  exact entry75JinBaerActual A N p₀ q₀ w₁ p w₂ q pg ph hp hq a₀ b₀ za zb ka kb
    sectionMap hs u v sq j r dst zero (lift ≫ eR.hom) eG.hom
    (by rw [Category.assoc,er,hb]) eg
    (entry75JinBaerEquiv p₀ q₀ u₀ v₀ orig a₀ b₀ i₀ inc hU hV F hF w rR pR _
      pr i hi hi' eR.hom j rh u v p w₁ w₂ wX h₁ h₂ lift hl hb)
    (entry75JinBaerEquivFirst w₁ p p₀ _ pg a a₀ ha ha' eG.hom j gh) read

#print axioms entry75JinBaerLift
end Q484.JointCrystal
