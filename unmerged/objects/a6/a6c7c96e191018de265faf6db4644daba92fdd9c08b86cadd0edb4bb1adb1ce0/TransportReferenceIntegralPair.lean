import Q484.CrystalFull.TransportReferenceClearPair
namespace Q484.Crystal
universe u
variable {M N : Type*} [Field M] [Field N]
def TransportReferenceIntegral (O : Type u) [CommRing O] [Algebra O M]
    (x y P Q D E B : M) (h : ℕ) : Prop :=
  D*P ∈ Algebra.adjoin O ({x,y} : Set M) ∧ D*Q ∈ Algebra.adjoin O ({x,y} : Set M) ∧
  TransportReferenceCleared O x y (P/Q) Q⁻¹ D E B h
theorem transport_reference_integral_make (O : Type u) [CommRing O] [Algebra O M]
    (x y P Q : M) (h : ℕ) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ (d : R) (b : S) (e : R),
    d.val*P ∈ R → d.val*Q ∈ R → IsCoprime z b → IsCoprime (Y*e) d →
    b.val = e.val^3 * z.val^h → b.val*(P/Q) ∈ S → b.val*Q⁻¹ ∈ S → e.val*(P/Q) ∈ R → e.val*Q⁻¹ ∈ R →
    TransportReferenceIntegral O x y P Q d.val e.val b.val h := by
  intro R S Y z d b e dp dq cb ce eq bu bw eu ew
  exact ⟨dp,dq,d,e,b,rfl,rfl,rfl,cb,ce,eq,bu,bw,eu,ew⟩

theorem transport_reference_integral_finite (O : Type u) [CommRing O] [Algebra O M]
    {x y P Q D E B : M} {h : ℕ} (a : TransportReferenceIntegral O x y P Q D E B h) :
    ∃ s : Finset O, ∀ A : Subring O, (∀ z ∈ s, z ∈ A) → TransportReferenceIntegral A x y P Q D E B h := by
  classical
  obtain ⟨s,hs⟩ := transport_reference_clear_finite O _ _ _ _ _ _ _ _ a.2.2
  obtain ⟨t,ht⟩ := transport_integral_adjoin_finite (R:=O) (S:=({x,y} : Set M))
    ({D*P,D*Q} : Finset M) (by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact a.1
      · exact a.2.1)
  refine ⟨s ∪ t,fun A ha => ?_⟩
  have J := ht A (fun z hz => ha z (Finset.mem_union_right _ hz))
  exact ⟨J _ (by simp),J _ (by simp),hs A (fun z hz => ha z (Finset.mem_union_left _ hz))⟩
theorem transport_reference_integral_pair {O F G : Type u} [CommRing O] [Field F] [Field G]
    [Algebra O M] [Algebra O N] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (j : F →+* G)
    (s : Finset O) (t : Finset F)
    {x y u w D E B : M} {x' y' u' w' D' E' B' : N} {h : ℕ}
    (a : TransportReferenceIntegral O x y u w D E B h)
    (b : TransportReferenceIntegral O x' y' u' w' D' E' B' h) :
    ∃ k : Subfield G, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp ρ) k) ∧
      (∀ z ∈ s, z ∈ transportPreimage (j.comp ρ) k) ∧ (∀ z ∈ t, j z ∈ k) ∧
      ∀ A : Subring O, transportPreimage (j.comp ρ) k ≤ A →
      TransportReferenceIntegral A x y u w D E B h ∧
      TransportReferenceIntegral A x' y' u' w' D' E' B' h := by
  classical
  obtain ⟨l,hl⟩ := transport_reference_integral_finite O a
  obtain ⟨r,hr⟩ := transport_reference_integral_finite O b
  obtain ⟨k,fin,onto,inc,ht⟩ := transport_preimage_embedded (p:=p) ρ sur j (s ∪ (l ∪ r)) t
  refine ⟨k,fin,onto,fun z hz => inc z (Finset.mem_union_left _ hz),ht,fun A hA => ?_⟩
  exact ⟨hl A (fun z hz => hA (inc z (Finset.mem_union_right _ (Finset.mem_union_left _ hz)))),
    hr A (fun z hz => hA (inc z (Finset.mem_union_right _ (Finset.mem_union_right _ hz))))⟩
#print axioms transport_reference_integral_pair
end Q484.Crystal
