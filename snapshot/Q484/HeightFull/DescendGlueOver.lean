import Q484.HeightFull.DescendGlueIso
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem descendGlueOver {K S Y : Scheme.{0}} {G B : Over K} (π : G ⟶ B)
    (b : B.left ⟶ S) (proj : Y ⟶ S)
    (R : ∀ W : Over K, (W ⟶ G) → (W.left ⟶ Y) → Prop)
    (nat : ∀ {W T : Over K} (f : T ⟶ W) (x : W ⟶ G) (y : W.left ⟶ Y),
      R W x y → R T (f ≫ x) (f.left ≫ y))
    (cmp : ∀ {W : Over K} {x z : W ⟶ G} {y w : W.left ⟶ Y},
      x ≫ π = z ≫ π → R W x y → R W z w → (y = w ↔ x = z))
    (base : ∀ {W : Over K} {x : W ⟶ G} {y : W.left ⟶ Y},
      R W x y → y ≫ proj = (x ≫ π).left ≫ b)
    {I : Type} (U : I → B.left.Opens) (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    (src : ∀ (W : Over K) (x : W ⟶ G) (i : I),
      Set.range (x ≫ π).left ⊆ Set.range (U i).ι → ∃ y, R W x y)
    (tgt : ∀ (W : Over K) (a : W ⟶ B) (y : W.left ⟶ Y) (i : I),
      Set.range a.left ⊆ Set.range (U i).ι → y ≫ proj = a.left ≫ b →
      ∃ x : W ⟶ G, x ≫ π = a ∧ R W x y) :
    ∃ e : G.left ≅ pullback b proj, e.hom ≫ pullback.fst b proj = π.left := by
  let P := fun (T : Scheme.{0}) (x : T ⟶ G.left) (y : T ⟶ pullback b proj) =>
    ∃ (a : T ⟶ B.left) (g : Over.mk (a ≫ B.hom) ⟶ G),
      g.left = x ∧ g ≫ π = Over.homMk a rfl ∧ y ≫ pullback.fst b proj = a ∧
      R _ g (y ≫ pullback.snd b proj)
  have pb {T : Scheme.{0}} {x : T ⟶ G.left} {y : T ⟶ pullback b proj} (h : P T x y) :
      y ≫ pullback.fst b proj = x ≫ π.left := by
    obtain ⟨a,g,rfl,hg,hy,_⟩ := h
    exact hy.trans (congrArg (fun k => k.left) hg).symm
  have pn {T V : Scheme.{0}} (f : V ⟶ T) (x : T ⟶ G.left) (y : T ⟶ pullback b proj)
      (h : P T x y) : P V (f ≫ x) (f ≫ y) := by
    obtain ⟨a,g,rfl,hg,hy,hr⟩ := h
    let k : Over.mk ((f ≫ a) ≫ B.hom) ⟶ Over.mk (a ≫ B.hom) :=
      Over.homMk f (Category.assoc _ _ _).symm
    refine ⟨f ≫ a,k ≫ g,rfl,?_,by rw [Category.assoc,hy],?_⟩
    · rw [Category.assoc k g π,hg]
      exact Over.OverMorphism.ext rfl
    · rw [Category.assoc f y (pullback.snd b proj)]
      exact nat k _ _ hr
  have pc {T : Scheme.{0}} {x z : T ⟶ G.left} {y w : T ⟶ pullback b proj}
      (h : P T x y) (k : P T z w) (eq : y ≫ pullback.fst b proj = w ≫ pullback.fst b proj) :
      y = w ↔ x = z := by
    obtain ⟨a,g,rfl,hg,hy,hr⟩ := h
    obtain ⟨a',g',rfl,hg',hw,hr'⟩ := k
    have ha := hy.symm.trans (eq.trans hw)
    cases ha
    have he := cmp (hg.trans hg'.symm) hr hr'
    exact ⟨fun e => congrArg (fun k => k.left) (he.mp (by rw [e])),
      fun e => pullback.hom_ext eq (he.mpr (Over.OverMorphism.ext e))⟩
  have ps (t : G.left) : ∃ V : G.left.Opens, t ∈ V ∧ ∃ y, P _ V.ι y := by
    obtain ⟨i,hi⟩ := cover (π.left t)
    let V := π.left ⁻¹ᵁ U i
    let a := V.ι ≫ π.left
    let g : Over.mk (a ≫ B.hom) ⟶ G := Over.homMk V.ι
      (by unfold a; rw [Category.assoc,Over.w]; rfl)
    have hg : g ≫ π = Over.homMk a rfl := Over.OverMorphism.ext rfl
    obtain ⟨y,hy⟩ := src _ g i (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨v,rfl⟩
      exact v.property)
    have hw : a ≫ b = y ≫ proj := (base hy).symm
    refine ⟨V,hi,pullback.lift _ _ hw,a,g,rfl,hg,pullback.lift_fst _ _ hw,?_⟩
    rw [pullback.lift_snd]
    exact hy
  have pt (t : (pullback b proj : Scheme.{0})) : ∃ V : (pullback b proj).Opens, t ∈ V ∧ ∃ x, P _ x V.ι := by
    obtain ⟨i,hi⟩ := cover (pullback.fst b proj t)
    let V := pullback.fst b proj ⁻¹ᵁ U i
    let a := V.ι ≫ pullback.fst b proj
    let k : Over.mk (a ≫ B.hom) ⟶ B := Over.homMk a rfl
    obtain ⟨g,hg,hr⟩ := tgt _ k (V.ι ≫ pullback.snd b proj) i (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨v,rfl⟩
      exact v.property) (by
        change _ = (V.ι ≫ pullback.fst b proj) ≫ b
        exact (Category.assoc V.ι (pullback.snd b proj) proj).trans
          ((congrArg (fun w => V.ι ≫ w) (pullback.condition (f := b) (g := proj)).symm).trans
            (Category.assoc V.ι (pullback.fst b proj) b).symm))
    exact ⟨V,hi,g.left,a,g,rfl,hg,rfl,hr⟩
  obtain ⟨e,he,_⟩ := descendGlueIso π.left (pullback.fst b proj) P pn
    (fun h k => (pc h k ((pb h).trans (pb k).symm)).mpr rfl)
    (fun h k => (pc h k rfl).mp rfl) pb ps pt
  exact ⟨e,he⟩

#print axioms descendGlueOver
end Q484.HeightFull
