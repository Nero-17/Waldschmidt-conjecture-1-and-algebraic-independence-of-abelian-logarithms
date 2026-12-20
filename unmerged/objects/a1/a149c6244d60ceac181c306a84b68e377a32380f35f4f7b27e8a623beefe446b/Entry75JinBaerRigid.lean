import Q484.JointCrystal.Entry75JinBaerLift
import Q484.JointCrystal.CurveBaerPointSum
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout
attribute [local instance] curve_multiply_hom
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {L : Type} [Field L]
variable {T H H₀ : Over (Spec (.of L))}
  [GrpObj T] [GrpObj H] [GrpObj H₀] [IsCommMonObj H₀]

theorem entry75JinBaerRigid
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
    [GrpObj X₀] [IsCommMonObj X₀] [GrpObj B] [GrpObj R₀] [IsCommMonObj R₀] [GrpObj R] [IsCommMonObj R]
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
    (θ : Additive Lˣ ≃+ fieldRows T L)
    (κ : (mapFieldPoints (L := L) q₀).ker ≃+ Additive Lˣ)
    (hk : ∀ z, mapFieldPoints b₀ (θ (κ z)) = z.val) :
    ∃ (_ : IsMonHom eG.hom) (_ : IsMonHom eR.hom),
    ∃ F : baerFibre (mapFieldPoints (L := L) p₀) (mapFieldPoints (L := L) q₀) →+ fieldRows R₀ L,
    ∃ overSum : ∀ z, mapFieldPoints pR (F z) = mapFieldPoints p₀ z.val.1,
    ∃ C : CurveBaerDiagram L (fieldRows Y L),
    ∀ (base : fieldRows A.variety L) (z : baerFibre (mapFieldPoints (L := L) p₀) (mapFieldPoints (L := L) q₀))
      (h : N • base = mapFieldPoints p₀ z.val.1),
      C.Evaluates
        (curveComparisonPoints A N pR w rR pr eR
          (baerPoint N (mapFieldPoints pR) base (F z) (h.trans (overSum z).symm)))
        (curveComparisonPoints A N p₀ w₁ p pg eG
          (baerPoint N (mapFieldPoints p₀) base z.val.1 h))
        (mapFieldPoints j (θ (κ ⟨z.val.2 - mapFieldPoints sectionMap base,by
          change mapFieldPoints q₀ (z.val.2 - mapFieldPoints sectionMap base) = 0
          rw [map_sub,show mapFieldPoints q₀ (mapFieldPoints sectionMap base) = N • base by
            rw [← curve_multiply_points A N]
            change Additive.ofMul ((base.toMul ≫ sectionMap) ≫ q₀) = _
            rw [Category.assoc,hs]; rfl,h,z.property,sub_self]⟩))) := by
  letI := (curve_rigid_pull A N p₀ r w₁ p pg hp a₀ a j ka ha ha' dst eG eg sg ng).1
  letI := (curve_rigid_pull A N pR r w rR pr hpR i₀ i j kr hi hi' dst eR er sr nr).1
  obtain ⟨wX,lift,h₁,h₂,hl,hb,_,_,δ,hδ,hd,C,ev⟩ :=
    entry75JinBaerLift A N p₀ q₀ w₁ p w₂ q pg ph hp hq a₀ b₀ za zb ka kb sectionMap hs
      u v sq j r dst zero u₀ v₀ orig quot π torusInc baseQ kernelQ pR i₀ milne mb mk
      w rR pr hpR kr a ha ha' i hi hi' eG eR eg er sg sr ng nr (AddMonoidHom.id (fieldRows Y L))
  have hF : (quot ≫ milne.hom) ≫ pR = u₀ ≫ p₀ := by rw [Category.assoc,mb,baseQ]
  let F := curveBaerPointSum p₀ q₀ u₀ v₀ orig (quot ≫ milne.hom)
  have overSum : ∀ z, mapFieldPoints pR (F z) = mapFieldPoints p₀ z.val.1 :=
    curve_baer_point_base p₀ q₀ u₀ v₀ orig (quot ≫ milne.hom) pR hF
  refine ⟨inferInstance,inferInstance,F,overSum,C,?_⟩
  intro base z h
  let x := (curveMultiplyPoints A N p₀ w₁ p pg).symm (baerPoint N _ base z.val.1 h)
  let y := (curveMultiplyPoints A N q₀ w₂ q ph).symm (baerPoint N _ base z.val.2 (h.trans z.property))
  let t := (curveMultiplyPoints A N pR w rR pr).symm (baerPoint N _ base (F z) (h.trans (overSum z).symm))
  have xp : x.toMul ≫ p = base.toMul := pg.lift_snd _ _ _
  have yq : y.toMul ≫ q = base.toMul := ph.lift_snd _ _ _
  have xw : x.toMul ≫ w₁ = z.val.1.toMul := pg.lift_fst _ _ _
  have yw : y.toMul ≫ w₂ = z.val.2.toMul := ph.lift_fst _ _ _
  let c := sq.lift x.toMul y.toMul (xp.trans yq.symm)
  have cu : c ≫ u = x.toMul := sq.lift_fst _ _ _
  have cv : c ≫ v = y.toMul := sq.lift_snd _ _ _
  have hc : c ≫ wX = ((curveBaerPoints p₀ q₀ u₀ v₀ orig).symm z).toMul := by
    apply orig.hom_ext
    · rw [Category.assoc,h₁,← Category.assoc,cu,xw]
      exact (orig.lift_fst _ _ _).symm
    · rw [Category.assoc,h₂,← Category.assoc,cv,yw]
      exact (orig.lift_snd _ _ _).symm
  have ht : c ≫ lift = t.toMul := by
    apply pr.hom_ext
    · rw [Category.assoc,hl,← Category.assoc,hc]
      exact (pr.lift_fst _ _ _).symm
    · rw [Category.assoc,hb,← Category.assoc,cu,xp]
      exact (pr.lift_snd _ _ _).symm
  have hv := ev x.toMul y.toMul (xp.trans yq.symm)
  change C.Evaluates (Additive.ofMul (c ≫ lift ≫ eR.hom)) (Additive.ofMul (x.toMul ≫ eG.hom))
    (Additive.ofMul (y.toMul ≫ δ ≫ j)) at hv
  rw [← Category.assoc,ht,← Category.assoc y.toMul] at hv
  have he : ∀ l : (mapFieldPoints (L := L) q₀).ker, l.val = z.val.2 - mapFieldPoints sectionMap base →
      y.toMul ≫ δ = (θ (κ l)).toMul := by
    intro l el
    apply (cancel_mono b₀).mp
    rw [Category.assoc,hd,GrpObj.comp_div,yw,← Category.assoc,yq]
    exact congrArg Additive.toMul ((hk l).trans el).symm
  let l : (mapFieldPoints (L := L) q₀).ker := ⟨z.val.2 - mapFieldPoints sectionMap base,by
          change mapFieldPoints q₀ (z.val.2 - mapFieldPoints sectionMap base) = 0
          rw [map_sub,show mapFieldPoints q₀ (mapFieldPoints sectionMap base) = N • base by
            rw [← curve_multiply_points A N]
            change Additive.ofMul ((base.toMul ≫ sectionMap) ≫ q₀) = _
            rw [Category.assoc,hs]; rfl,h,z.property,sub_self]⟩
  rw [he l rfl] at hv
  exact hv

#print axioms entry75JinBaerRigid
end Q484.JointCrystal
