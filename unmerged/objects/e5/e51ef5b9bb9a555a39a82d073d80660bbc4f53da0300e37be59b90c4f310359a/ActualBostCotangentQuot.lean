import Q484.HeightFull.ActualBostCotangentCompose
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  (E F : VectorExtension A) (b : Fin F.degree → L)
  {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))

def actualBostPushRel (a d : (T ⟶ E.total) × (Fin F.degree → Γ(T.left,⊤))) : Prop :=
  ∃ z : Γ(T.left,⊤), a.1 = d.1 * (E.kernel T (fun _ => z)).toMul ∧
    d.2 = a.2 + (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))

def actualBostPushQuot : ActualBostPushTest E F b where
  P := fun t => Quot (actualBostPushRel E F b t)
  send := fun t x => Quot.mk (actualBostPushRel E F b t) (x,0)
  inc := fun t v => Quot.mk (actualBostPushRel E F b t) (1,v)
  ker := by
    intro U t z
    apply Quot.sound
    exact ⟨z,(one_mul _).symm,(zero_add _).symm⟩

theorem actualBostPushTransition (x : T ⟶ E.total) (v : Fin F.degree → Γ(T.left,⊤))
    (z : Γ(T.left,⊤)) :
    Quot.mk (actualBostPushRel E F b s) (x * (E.kernel T (fun _ => z)).toMul,v) =
      Quot.mk (actualBostPushRel E F b s)
        (x,v + fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) :=
  Quot.sound ⟨z,rfl,rfl⟩

def actualBostPushEval (u : ActualArrowOver E F L) (hu : actualBostAll u b) :
    Quot (actualBostPushRel E F b s) → (T ⟶ F.total) := by
  refine Quot.lift (fun a => u.app s a.1 * (F.kernel T a.2).toMul) ?_
  rintro ⟨x,v⟩ ⟨y,w⟩ ⟨z,hx,hw⟩
  change x = y * _ at hx
  change w = v + _ at hw
  subst x w
  dsimp only
  rw [u.mul, map_add, hu T s z]
  change (u.app s y * u.app s (E.kernel T (fun _ => z)).toMul) * (F.kernel T v).toMul = u.app s y * ((F.kernel T v).toMul * u.app s (E.kernel T (fun _ => z)).toMul)
  rw [mul_assoc, mul_comm (u.app s (E.kernel T (fun _ => z)).toMul)]

#print axioms actualBostPushQuot
#print axioms actualBostPushTransition
#print axioms actualBostPushEval
end
end Q484.HeightFull

