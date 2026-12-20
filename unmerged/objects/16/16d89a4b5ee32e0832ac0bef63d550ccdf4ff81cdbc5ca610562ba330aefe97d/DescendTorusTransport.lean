import Q484.HeightFull.DescendSquare
import Q484.HeightFull.GoodOpenGroup
import Q484.HeightFull.GoodOpenCoherence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 160000

variable {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]

theorem descendTorusCoherence (J : Type)
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    (torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).map (torusLift R S J)) ≫
      (goodOpenIso (schemeTorus R J) (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).hom = torusLift R K J := by
  have hs : (torusScalar S K J).comp (torusScalar R S J) = torusScalar R K J := by
    apply torusRing_ext
    · intro r
      simp only [RingHom.comp_apply, scalar_comm, h]
    · intro j
      simp only [RingHom.comp_apply, scalar_var]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, goodOpenIso_fst, goodOpenTorus_fst, hs]
    symm; exact pullback.lift_fst _ _ _
  · exact (Over.w _).trans (Over.w _).symm

def DescendTorusLaw {C D : Type _} [Category C] [Category D] (F : C ⥤ D)
    {A B X : C} {T U G Y : D} (m : A ≅ B) (n : T ≅ U)
    (t : T ⟶ F.obj A) (q : F.obj B ≅ U) (r : F.obj X ≅ Y)
    (e : G ≅ Y) (c : T ⟶ G) (d : B ⟶ X) : Prop :=
  F.map d ≫ r.hom = q.hom ≫ n.inv ≫ c ≫ e.hom →
    c ≫ (e ≪≫ r.symm).hom = t ≫ F.map (m.hom ≫ d)

theorem descendTorusGlue {C D : Type _} [Category C] [Category D] (F : C ⥤ D)
    {A B X : C} {T U G Y : D} (m : A ≅ B) (n : T ≅ U)
    (t : T ⟶ F.obj A) (q : F.obj B ≅ U) (r : F.obj X ≅ Y)
    (e : G ≅ Y) (c : T ⟶ G) (d : B ⟶ X)
    (a : A ⟶ B) (b : T ⟶ U) (ha : m.hom = a) (hb : n.hom = b)
    (hc : (t ≫ F.map a) ≫ q.hom = b) :
    DescendTorusLaw F m n t q r e c d := by
  intro hd
  subst a; subst b
  apply (cancel_mono r.hom).mp
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Functor.map_comp, Category.assoc, Category.assoc, hd,
    ← Category.assoc t, ← Category.assoc, hc, Iso.hom_inv_id_assoc]

theorem descendTorusTransport
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G)
    (d : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (schemeTorus R J) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X) :
    DescendTorusLaw (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K))))
    (torusBaseChangeIso R S J) (torusBaseChangeIso R K J) (torusLift S K J)
    (goodOpenIso (schemeTorus R J) (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w)
    (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w)
    iso c d := by
  exact descendTorusGlue (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K))))
    (torusBaseChangeIso R S J) (torusBaseChangeIso R K J) (torusLift S K J)
    (goodOpenIso (schemeTorus R J) (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w)
    (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w)
    iso c d (torusLift R S J) (torusLift R K J)
    (torusBaseChangeIso_hom R S J) (torusBaseChangeIso_hom R K J)
    (descendTorusCoherence J h w)
theorem descendTorusIncl
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom)) :
    ∃ incl : schemeTorus S J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj X,
      c ≫ (iso ≪≫ (goodOpenIso X (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom (algebraMap S K))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) w).symm).hom =
        torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).map incl := by
  obtain ⟨d,hd⟩ := sq
  exact ⟨(torusBaseChangeIso R S J).hom ≫ d, descendTorusTransport h w X iso c d hd⟩

#print axioms descendTorusIncl
#print axioms descendTorusCoherence
#print axioms descendTorusTransport
end Q484.HeightFull

