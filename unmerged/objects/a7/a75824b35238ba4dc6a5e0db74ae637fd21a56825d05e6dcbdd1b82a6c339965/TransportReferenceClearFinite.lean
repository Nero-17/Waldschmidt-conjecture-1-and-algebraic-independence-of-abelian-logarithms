import Q484.CrystalFull.TransportIntegralInjectDescent
import Q484.CrystalFull.TransportReferencePreimageMap
namespace Q484.Crystal
set_option maxHeartbeats 3500000
universe u
variable {M : Type*} [Field M]
def TransportReferenceCleared (O : Type u) [CommRing O] [Algebra O M]
    (x y u w D E B : M) (h : ℕ) : Prop :=
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∃ (d e : R) (b : S), d.val = D ∧ e.val = E ∧ b.val = B ∧
      IsCoprime (⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩ : S) b ∧
      IsCoprime ((⟨y,Algebra.subset_adjoin (by simp)⟩ : R)*e) d ∧
      b.val = e.val^3 * (y⁻¹)^h ∧ b.val*u ∈ S ∧ b.val*w ∈ S ∧ e.val*u ∈ R ∧ e.val*w ∈ R

theorem transport_reference_clear_finite (O : Type u) [CommRing O] [Algebra O M]
    (x y u w D E B : M) (h : ℕ) (given : TransportReferenceCleared O x y u w D E B h) :
    ∃ s : Finset O, ∀ A : Subring O, (∀ z ∈ s, z ∈ A) → TransportReferenceCleared A x y u w D E B h := by
  classical
  obtain ⟨d,e,b,rfl,rfl,rfl,⟨a,c,hb⟩,⟨l,r,hd⟩,ov,bu,bw,eu,ew⟩ := given
  obtain ⟨s,hs⟩ := transport_integral_adjoin_finite (R:=O) (S:=({x,y} : Set M))
    ({d.val,e.val,l.val,r.val,e.val*u,e.val*w} : Finset M) (by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
      · exact d.property
      · exact e.property
      · exact l.property
      · exact r.property
      · exact eu
      · exact ew)
  obtain ⟨t,ht⟩ := transport_integral_adjoin_finite (R:=O) (S:=({x/y,y⁻¹} : Set M))
    ({b.val,a.val,c.val,b.val*u,b.val*w} : Finset M) (by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · exact b.property
      · exact a.property
      · exact c.property
      · exact bu
      · exact bw)
  refine ⟨s ∪ t,fun A ha => ?_⟩
  have H := hs A (fun z hz => ha z (Finset.mem_union_left _ hz))
  have J := ht A (fun z hz => ha z (Finset.mem_union_right _ hz))
  refine ⟨⟨d.val,H _ (by simp)⟩,⟨e.val,H _ (by simp)⟩,⟨b.val,J _ (by simp)⟩,
    rfl,rfl,rfl,?_,?_,ov,J (b.val*u) (by simp),J (b.val*w) (by simp),
    H (e.val*u) (by simp),H (e.val*w) (by simp)⟩
  · refine ⟨⟨a.val,J _ (by simp)⟩,⟨c.val,J _ (by simp)⟩,?_⟩
    have h₁ := congrArg Subtype.val hb
    exact Subtype.ext h₁
  · refine ⟨⟨l.val,H _ (by simp)⟩,⟨r.val,H _ (by simp)⟩,?_⟩
    have h₂ := congrArg Subtype.val hd
    exact Subtype.ext h₂
#print axioms transport_reference_clear_finite
end Q484.Crystal
