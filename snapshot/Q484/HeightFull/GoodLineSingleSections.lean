import Q484.HeightFull.GoodLinePullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {T U : Scheme.{0}} {Y Z : Over T} {B S : Over U} {I : Type}

theorem goodLineSectionsDescend {A M : Over U} (π : M ⟶ A) (q : M ⟶ S)
    (p : A ⟶ B) (f : S ⟶ B) (h : π ≫ p = q ≫ f)
    (d : B ⟶ A) (hd : d ≫ p = 𝟙 B)
    (hs : ∀ y : A.left, ∃ V : A.left.Opens, y ∈ V ∧
      ∃ s : V.toScheme ⟶ M.left, s ≫ π.left = V.ι) :
    ∀ y : B.left, ∃ V : B.left.Opens, y ∈ V ∧
      ∃ s : V.toScheme ⟶ S.left, s ≫ f.left = V.ι := by
  intro y
  obtain ⟨V, hy, s, he⟩ := hs (d.left y)
  have hw : π.left ≫ p.left = q.left ≫ f.left := congrArg (fun a => a.left) h
  have hi : d.left ≫ p.left = 𝟙 B.left := congrArg (fun a => a.left) hd
  let W := d.left ⁻¹ᵁ V
  refine ⟨W, hy, d.left.resLE V W le_rfl ≫ s ≫ q.left, ?_⟩
  rw [Category.assoc, Category.assoc, ← hw, ← Category.assoc s, he, ← Category.assoc,
    Scheme.Hom.resLE_comp_ι, Category.assoc, hi, Category.comp_id]

theorem goodLineSingleSections (u : U ⟶ T) (pr : I → (Z ⟶ Y))
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr)) (i : I)
    (d : B ≅ (Over.pullback u).obj Y)
    (E : Over Z.left) (zero : Z.left ⟶ E.left)
    (charts : ∀ y : Z.left, ∃ V : Z.left.Opens, y ∈ V ∧ GoodLineChart E zero V)
    (f : S ⟶ B) (q : (Over.pullback u).obj (lineFactor Z (goodLinePunctured charts)) ⟶ S)
    (hs : IsPullback ((Over.pullback u).map (lineProjection Z (goodLinePunctured charts))) q
      ((Over.pullback u).map (pr i) ≫ d.inv) f) :
    ∀ y : B.left, ∃ V : B.left.Opens, y ∈ V ∧
      ∃ s : V.toScheme ⟶ S.left, s ≫ f.left = V.ι := by
  let Δ := Fan.IsLimit.lift (baseChangeFan u pr fan) (fun _ => d.hom)
  have hd : Δ ≫ (Over.pullback u).map (pr i) = d.hom :=
    Fan.IsLimit.fac (baseChangeFan u pr fan) (fun _ => d.hom) i
  refine goodLineSectionsDescend _ _ _ _ hs.w Δ
    (by rw [← Category.assoc, hd, Iso.hom_inv_id]) ?_
  apply baseChangeSections
  intro y
  obtain ⟨V, hy, hv⟩ := charts y
  exact ⟨V, hy, hv.chart.punctured_section (goodLine_zero_section charts)
    (goodLineInclusion charts) (goodLineInclusion_range charts)⟩

end Q484.Height
