import Q484.CrystalFull.TransportTorsorArmFraction24
namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option backward.isDefEq.respectTransparency true

/-- Specialize either open of torsorFractionBoth24 to the readings of
transport_reference_reduce_local24. -/
theorem torsorReadFraction24
    {R X Y Z B k C K S : Type u} [CommRing R] [CommRing X] [CommRing Y]
    [CommRing Z] [CommRing B] [CommRing k] [CommRing C] [CommRing K] [CommRing S]
    [Algebra R X] [Algebra R Y] [Algebra R Z] [Algebra k C] [Algebra C B]
    [Algebra k K] [Algebra R K]
    {I : Ideal R} {q : ℕ} {input output : Fin 2 → X}
    (δ : S →+* k) (ρ : S →+* R) (compat : ∀ s, algebraMap k K (δ s) = algebraMap R K (ρ s))
    (a b : C) (w : Fin 2 → B) (u v : Y) (x y : Z)
    (L : Z →ₐ[R] Y ⧸ I.map (algebraMap R Y))
    (g : B →+* Y ⧸ I.map (algebraMap R Y))
    (constants : ∀ z r, algebraMap k K z = algebraMap R K r →
      g (algebraMap C B (algebraMap k C z)) = Ideal.Quotient.mk _ (algebraMap R Y r))
    (coords : ∀ i, g (algebraMap C B (![a,b] i)) = Ideal.Quotient.mk _ (![u,v] i))
    (images : ∀ i, g (w i) = L (![x,y] i))
    (fraction : ∀ (A : Fin 2 → Y) (x' y' : Z)
        (L' : Z →ₐ[R] Y ⧸ I.map (algebraMap R Y))
        (g' : B →+* Y ⧸ I.map (algebraMap R Y)),
      (∀ z, g' (algebraMap C B (algebraMap k C (δ z))) =
        Ideal.Quotient.mk _ (algebraMap R Y (ρ z))) →
      (∀ i, g' (algebraMap C B (![a,b] i)) = Ideal.Quotient.mk _ (A i)) →
      (∀ i, g' (w i) = ![L' x',L' y'] i) →
      transportResidueFraction23 I q input output A x' y' L') :
    transportResidueFraction23 I q input output ![u,v] x y L := by
  refine fraction _ x y L g (fun s => constants _ _ (compat s)) coords ?_
  intro i
  rw [images]
  fin_cases i <;> rfl
#print axioms torsorReadFraction24

/-- Apply once to each of the two open charts. -/
theorem torsorReadVectors24 {A B C D X : Type*}
    (base : A → B) (f : B → X) (src : A → C) (target : C → X)
    (pull : D → B) (ext : D → X)
    (h : ∀ z, target (src z) = f (base z))
    (k : ∀ z, ext z = f (pull z))
    (a b : A) (c d : D) :
    f ∘ base ∘ ![a,b] = ![target (src a),target (src b)] ∧
    f ∘ (pull ∘ ![c,d]) = ![ext c,ext d] := by
  constructor
  · funext i
    fin_cases i
    · exact (h a).symm
    · exact (h b).symm
  · funext i
    fin_cases i
    · exact (k c).symm
    · exact (k d).symm
#print axioms torsorReadVectors24
end Q484.CrystalFull
