import JMapSevenN7ReductionSchemeRadius
import JMapSevenN7FullChartFlat

open CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {O R V L : Type} [CommRing O] [CommRing R] [CommRing V] [CommRing L]

private theorem n7IntegralLiftKer (I : Ideal R) (F : R →+* V) :
    (∃! a : R ⧸ I →+* V, a.comp (Ideal.Quotient.mk I) = F) ↔ I ≤ RingHom.ker F := by
  constructor
  · rintro ⟨a,ha,_⟩ x hx
    change F x = 0
    rw [← ha,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro h
    have kill : ∀ x ∈ I, F x = 0 := fun _ hx => h hx
    refine ⟨Ideal.Quotient.lift I F kill,Ideal.Quotient.lift_comp_mk I F kill,?_⟩
    intro a ha
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.lift_mk]
    exact DFunLike.congr_fun ha x

private theorem n7GenericSpecKer (I : Ideal R) (F : R →+* L) :
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    IsClosedImmersion i ∧ (I ≤ RingHom.ker F ↔
      ∃! y : Spec (.of L) ⟶ Spec (.of (R ⧸ I)), y ≫ i = Spec.map (CommRingCat.ofHom F)) := by
  intro i
  haveI ci : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of R) I
  refine ⟨ci,?_,?_⟩
  · intro h
    obtain ⟨a,ha,_⟩ := (n7IntegralLiftKer I F).mpr h
    have eq : Spec.map (CommRingCat.ofHom a) ≫ i = Spec.map (CommRingCat.ofHom F) := by
      unfold i
      rw [← Spec.map_comp,← ha] <;> rfl
    exact ⟨_,eq,fun _ hy => (cancel_mono i).mp (hy.trans eq.symm)⟩
  · rintro ⟨y,hy,_⟩
    have eq : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage y =
        CommRingCat.ofHom F := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_preimage]
      exact hy
    have hf : (Spec.preimage y).hom.comp (Ideal.Quotient.mk I) = F :=
      congrArg CommRingCat.Hom.hom eq
    intro x hx
    change F x = 0
    rw [← hf,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

theorem n7IntegralGenericLift [Algebra O R] (π : O) (z : R)
    (u : O →+* V) (ι : V →+* L) (hinj : Function.Injective ι)
    (G : R →+* V) (hG : G.comp (algebraMap O R) = u) :
    let t := algebraMap O R π
    let J := Ideal.span (Set.range (fun _ : Unit => z))
    let H := JPGeoSatIdeal t J
    let T := Localization.Away t
    let loc := algebraMap R T
    let H' := Ideal.map loc H
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H'))
    let α : R ⧸ H →+* T ⧸ H' := Ideal.quotientMap H' loc Ideal.le_comap_map
    H' = Ideal.map loc J →
    ∀ g : T →+* L, g.comp loc = ι.comp G →
      IsClosedImmersion i ∧
      (N7SchemeLift H G u ↔ G z = 0) ∧
      (G z = 0 ↔ ∃! y : Spec (.of L) ⟶ Spec (.of (T ⧸ H')),
        y ≫ i = Spec.map (CommRingCat.ofHom g)) ∧
      α.comp (Ideal.Quotient.mk H) = (Ideal.Quotient.mk H').comp loc ∧
      ∀ (a : R ⧸ H →+* V) (b : T ⧸ H' →+* L),
        a.comp (Ideal.Quotient.mk H) = G → b.comp (Ideal.Quotient.mk H') = g →
        b.comp α = ι.comp a := by
  intro t J H T loc H' i α hmap g hg
  have ker : Ideal.comap loc (RingHom.ker g) = RingHom.ker G := by
    ext x
    change g (loc x) = 0 ↔ G x = 0
    have eq : g (loc x) = ι (G x) := DFunLike.congr_fun hg x
    rw [eq]
    exact ⟨fun h => hinj (h.trans (map_zero ι).symm),fun h => by rw [h,map_zero]⟩
  have transfer (I : Ideal R) : Ideal.map loc I ≤ RingHom.ker g ↔ I ≤ RingHom.ker G := by
    rw [Ideal.map_le_iff_le_comap,ker]
  have single : J ≤ RingHom.ker G ↔ G z = 0 := by
    unfold J
    rw [Ideal.span_le]
    constructor
    · intro h
      exact h (show z ∈ Set.range (fun _ : Unit => z) from ⟨(),rfl⟩)
    · rintro h _ ⟨_,rfl⟩
      exact h
  have generic : H' ≤ RingHom.ker g ↔ G z = 0 := by
    rw [hmap,transfer,single]
  obtain ⟨_,_,_,hOver⟩ := n7SpecQuotientOver H G u hG
  obtain ⟨ci,hSpec⟩ := n7GenericSpecKer H' g
  have hIntegral := hOver.trans ((n7IntegralLiftKer H G).trans ((transfer H).symm.trans generic))
  have square : α.comp (Ideal.Quotient.mk H) = (Ideal.Quotient.mk H').comp loc := by
    apply RingHom.ext
    intro x
    exact Ideal.quotientMap_mk (I := H') (J := H) (f := loc) (H := Ideal.le_comap_map) (x := x)
  refine ⟨ci,hIntegral,generic.symm.trans hSpec,square,?_⟩
  intro a b ha hb
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hα : α (Ideal.Quotient.mk H x) = Ideal.Quotient.mk H' (loc x) :=
    DFunLike.congr_fun square x
  have ea : a (Ideal.Quotient.mk H x) = G x := DFunLike.congr_fun ha x
  have eb : b (Ideal.Quotient.mk H' (loc x)) = g (loc x) := DFunLike.congr_fun hb (loc x)
  rw [RingHom.comp_apply,RingHom.comp_apply,hα,ea,eb]
  exact DFunLike.congr_fun hg x

#print axioms n7IntegralGenericLift
end
end Q484.PackSeven
