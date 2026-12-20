import Q484.CrystalFull.TransportTorsorAffineWide24
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter
universe u

theorem torsorReadInjective25 {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (g : A →+* C) (j : B →+* C) (r : C →+* D) (inj : Function.Injective r)
    (t : Fin 2 → A) (w : Fin 2 → B)
    (first : r (g (t 0)) = r (j (w 0))) (second : r (g (t 1)) = r (j (w 1))) :
    ∀ i, g (t i) = j (w i) := by
  intro i
  fin_cases i
  · exact inj first
  · exact inj second

theorem torsorReadAway25 {A B L : Type u} [CommRing A] [CommRing B] [Field L]
    [Algebra A B] (d : A) [IsLocalization.Away d B]
    (r : B →+* L) (inj : Function.Injective (r.comp (algebraMap A B))) :
    Function.Injective r := by
  intro a b hab
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers d) (a-b)
  change (a-b)*algebraMap A B s.val = algebraMap A B p at hs
  have e := congrArg r hs
  rw [map_mul,map_sub,hab,sub_self,zero_mul] at e
  have z : p = 0 := inj (e.symm.trans (map_zero (r.comp (algebraMap A B))).symm)
  rw [z,map_zero] at hs
  exact sub_eq_zero.mp ((IsLocalization.map_units B s).mul_right_cancel
    (hs.trans (zero_mul _).symm))

variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S U V W k κ : Type u} [CommRing O] [CommRing S] [CommRing U] [CommRing V]
    [CommRing W] [Field k] [Finite k] [Field κ] [Algebra O κ] [Algebra k κ]
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true

theorem torsorAffineRead25
    (C₁ : WeierstrassCurve.Affine O) (C₂ : WeierstrassCurve.Affine k)
    (eq : C₂.map (algebraMap k κ) = C₁.map (algebraMap O κ))
    (surO : Function.Surjective (algebraMap O κ))
    (D : MvPolynomial (Fin 2) O) (E : MvPolynomial (Fin 2) k)
    (hD : map (algebraMap O κ) D = map (algebraMap k κ) E)
    [Algebra (WeierstrassCurve.Affine.CoordinateRing C₁) U] [Algebra (WeierstrassCurve.Affine.CoordinateRing C₂) W] [Algebra (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap O (WeierstrassCurve.Affine.CoordinateRing C₁)) ![traceFrobX C₁,traceFrobY C₁]) D) U]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing C₂)) ![traceFrobX C₂,traceFrobY C₂]) E) W]
    [IsLocalization.Away ((eval₂Hom (algebraMap κ (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ)))) ![traceFrobX (C₁.map (algebraMap O κ)),traceFrobY (C₁.map (algebraMap O κ))]) (map (algebraMap O κ) D)) V]
    [Algebra O U] [IsScalarTower O C₁.CoordinateRing U]
    (hp : p.Prime) (hq : 1 < p^r) (α : O →+* traceTransportBall K)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, algebraMap O κ x = algebraMap k κ (δ y) → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r) :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap (WeierstrassCurve.Affine.CoordinateRing C₁) U ((eval₂Hom (algebraMap O (WeierstrassCurve.Affine.CoordinateRing C₁)) ![traceFrobX C₁,traceFrobY C₁]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ))) V ((eval₂Hom (algebraMap κ (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ)))) ![traceFrobX (C₁.map (algebraMap O κ)),traceFrobY (C₁.map (algebraMap O κ))]) (map (algebraMap O κ) p))) ∧
      (∀ p, j (algebraMap (WeierstrassCurve.Affine.CoordinateRing C₂) W ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing C₂)) ![traceFrobX C₂,traceFrobY C₂]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ))) V ((eval₂Hom (algebraMap κ (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ)))) ![traceFrobX (C₁.map (algebraMap O κ)),traceFrobY (C₁.map (algebraMap O κ))]) (map (algebraMap k κ) p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), ∀ {L : Type u} [Field L] (readV : V →+* L),
      Function.Injective (readV.comp (algebraMap (C₁.map (algebraMap O κ)).CoordinateRing V)) →
      readV (g (t 0)) = readV (j (w 0)) →
      readV (g (t 1)) = readV (j (w 1)) →
    ∀ᶠ m : ℕ in atTop, ∀ {R X Y : Type u} [CommRing R] [CommRing X] [CommRing Y]
      [Algebra R X] [Algebra R Y] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      let I := Ideal.span {(p:R)}
      ∀ [Algebra O X] [IsScalarTower O R X] (f : U →ₐ[O] X)
        (a : Fin 2 → Y) {Z : Type u} [CommRing Z] [Algebra R Z] (x y : Z) (L : Z →ₐ[R] Y ⧸ (I.map (algebraMap R Y))) (g : W →+* Y ⧸ (I.map (algebraMap R Y))),
      (∀ z, g (algebraMap C₂.CoordinateRing W (algebraMap k C₂.CoordinateRing (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (π (β z)))) →
      (∀ i, g (algebraMap C₂.CoordinateRing W (![traceFrobX C₂,traceFrobY C₂] i)) = Ideal.Quotient.mk _ (a i)) →
      (∀ i, g (w i) = ![L x,L y] i) →
      transportResidueFraction23 I (p^(r*m))
        (f.toRingHom ∘ algebraMap C₁.CoordinateRing U ∘ ![traceFrobX C₁,traceFrobY C₁]) (f.toRingHom ∘ t) a x y L := by
  obtain ⟨g,j,hg,hj,h⟩ := torsorAffineWide24 (κ:=κ) (U:=U) (V:=V) (W:=W)
    C₁ C₂ eq surO D E hD hp hq α β δ sur hρ ker card dvd
  refine ⟨g,j,hg,hj,?_⟩
  intro t w L _ readV inj first second
  exact h t w (torsorReadInjective25 g j readV
    (torsorReadAway25 ((eval₂Hom (algebraMap κ (WeierstrassCurve.Affine.CoordinateRing (C₁.map (algebraMap O κ)))) ![traceFrobX (C₁.map (algebraMap O κ)),traceFrobY (C₁.map (algebraMap O κ))]) (map (algebraMap O κ) D)) readV inj)
    t w first second)
#print axioms torsorAffineRead25

theorem torsorAffineEmbedding25 {κ V : Type u} [Field κ] [CommRing V]
    (C : WeierstrassCurve.Affine κ) [Algebra C.CoordinateRing V]
    (d : C.CoordinateRing) [IsLocalization.Away d V] (hd : d ≠ 0) :
    ∃ readV : V →+* C.FunctionField,
      (∀ a, readV (algebraMap C.CoordinateRing V a) =
        algebraMap C.CoordinateRing C.FunctionField a) ∧
      Function.Injective (readV.comp (algebraMap C.CoordinateRing V)) ∧
      Function.Injective readV := by
  have inj := IsFractionRing.injective C.CoordinateRing C.FunctionField
  have unit : IsUnit (algebraMap C.CoordinateRing C.FunctionField d) :=
    isUnit_iff_ne_zero.mpr (fun e => hd (inj (e.trans (map_zero _).symm)))
  let readV : V →+* C.FunctionField := IsLocalization.Away.lift d unit
  have eq (a) : readV (algebraMap C.CoordinateRing V a) =
      algebraMap C.CoordinateRing C.FunctionField a :=
    IsLocalization.Away.lift_eq d (S:=V) (g:=algebraMap C.CoordinateRing C.FunctionField) unit a
  have hi : Function.Injective (readV.comp (algebraMap C.CoordinateRing V)) := by
    intro a b h
    exact inj ((eq a).symm.trans (h.trans (eq b)))
  exact ⟨readV,eq,hi,torsorReadAway25 d readV hi⟩
#print axioms torsorAffineEmbedding25

theorem torsorAffineCrossRead25 {U W V L : Type u} [CommRing U] [CommRing W]
    [CommRing V] [Field L] (g : U →+* V) (j : W →+* V)
    (readV : V →+* L) (inj : Function.Injective readV)
    (t : Fin 2 → U) (w : Fin 2 → W)
    (P D Q E : Fin 2 → L)
    (ht : ∀ i, readV (g (t i)) * D i = P i)
    (hw : ∀ i, readV (j (w i)) * E i = Q i)
    (hd : ∀ i, D i ≠ 0) (he : ∀ i, E i ≠ 0)
    (cross : ∀ i, P i * E i = Q i * D i) :
    ∀ i, g (t i) = j (w i) := by
  intro i
  apply inj
  apply mul_right_cancel₀ (mul_ne_zero (hd i) (he i))
  rw [← mul_assoc, ht, cross, mul_comm (D i) (E i), ← mul_assoc, hw]
#print axioms torsorAffineCrossRead25

theorem torsorReadLocalUnique25 {A B V L P : Type u} [CommRing A] [CommRing B]
    [CommRing V] [CommRing L] [Algebra A B] (d : A) [IsLocalization.Away d B]
    (eval : P → A) (sur : Function.Surjective eval)
    (g : B →+* V) (r : V →+* L) (s : B →+* L)
    (read : ∀ p, r (g (algebraMap A B (eval p))) = s (algebraMap A B (eval p))) :
    ∀ x, r (g x) = s x := by
  suffices e : r.comp g = s from fun x => DFunLike.congr_fun e x
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := sur x
  exact read p
#print axioms torsorReadLocalUnique25
end Q484.CrystalFull
