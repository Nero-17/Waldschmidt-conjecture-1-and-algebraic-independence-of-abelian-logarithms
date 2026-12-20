import Q484.HeightFull.ActualBostCotangentPush
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}

structure ActualBostPushTest (E F : VectorExtension A) (b : Fin F.degree → L) where
  P : ∀ {T : Over (Spec (.of K))}, (T ⟶ Over.mk (fieldSpecMap K L)) → Type
  send : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
    (T ⟶ E.total) → P s
  inc : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
    (Fin F.degree → Γ(T.left,⊤)) → P s
  ker : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)),
    send s (E.kernel T (fun _ => z)).toMul =
      inc s (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))

variable {D : Type*} [Category D] {X Y : D}
  (p : ActualBostPushTest E F b)

structure ActualBostPushRealize (X Y : D) where
  act : (X ≅ Y) → ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
    p.P s → (T ⟶ F.total)
  fixed : ∀ i {T} (s : T ⟶ Over.mk (fieldSpecMap K L)) z, act i s (p.inc s z) = (F.kernel T z).toMul
  nat : ∀ i {T U} (a : U ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L)) x,
    a ≫ act i s (p.send s x) = act i (a ≫ s) (p.send (a ≫ s) (a ≫ x))
  mul : ∀ i {T} (s : T ⟶ Over.mk (fieldSpecMap K L)) x y,
    act i s (p.send s (x * y)) = act i s (p.send s x) * act i s (p.send s y)
  proj : ∀ i {T} (s : T ⟶ Over.mk (fieldSpecMap K L)) x,
    act i s (p.send s x) ≫ F.projection = x ≫ E.projection

variable (r : ActualBostPushRealize p X Y)

def actualBostCotangentCompose (r : ActualBostPushRealize p X Y) (i : X ≅ Y) :
    {u : ActualArrowOver E F L // actualBostAll u b} := by
  refine ⟨⟨fun s x => r.act i s (p.send s x), r.nat i, r.mul i, r.proj i⟩, ?_⟩
  intro T s z
  change _ = Additive.ofMul (r.act i s (p.send s _))
  rw [p.ker, r.fixed]
  rfl

#print axioms actualBostCotangentCompose
end Q484.HeightFull
