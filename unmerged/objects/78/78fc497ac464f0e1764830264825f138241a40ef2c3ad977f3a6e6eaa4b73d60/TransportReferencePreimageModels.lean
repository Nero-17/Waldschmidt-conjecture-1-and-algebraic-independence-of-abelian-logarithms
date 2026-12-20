import Q484.CrystalFull.TransportReferencePreimageMap
namespace Q484.Crystal
open Q484.CrystalFull
universe u
variable {O F G : Type u} [CommRing O] [Field F] [Field G]
theorem transport_preimage_models {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (j : F →+* G)
    {ι τ σ : Type*} [Finite ι] [Finite τ]
    (W : ι → WeierstrassCurve O) [∀ i, (W i).IsElliptic]
    (T : ι → Bool × Bool → MvPolynomial Bool O)
    (P : τ → MvPolynomial σ O) (s : Finset O) (t : Finset F) :
    ∃ k : Subfield G, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp ρ) k) ∧
      let B := transportPreimage (j.comp ρ) k
      (∀ x ∈ s, x ∈ B) ∧ (∀ z ∈ t, j z ∈ k) ∧
      (∀ i, ∃ (V : WeierstrassCurve B) (U : Bool × Bool → MvPolynomial Bool B),
        V.IsElliptic ∧ V.map B.subtype = W i ∧ ∀ l, MvPolynomial.map B.subtype (U l) = T i l) ∧
      (∀ i, ∃ Q : MvPolynomial σ B, MvPolynomial.map B.subtype Q = P i) := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite τ
  choose c h using fun i => model_and_graph (W i) (T i)
  obtain ⟨k,fin,onto,inc,ht⟩ := transport_preimage_embedded (p:=p) ρ sur j
    (s ∪ (Finset.univ.biUnion c ∪ Finset.univ.biUnion (fun i => (P i).coeffs))) t
  let B := transportPreimage (j.comp ρ) k
  refine ⟨k,fin,onto,fun x hx => inc x (Finset.mem_union_left _ hx),ht,?_,?_⟩
  · intro i
    apply h i B
    exact fun x hx => inc _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)))
  · intro i
    have mem (d : σ →₀ ℕ) (hd : d ∈ (P i).support) : (P i).coeff d ∈ B := by
      exact inc _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩)))
    refine ⟨∑ d ∈ (P i).support.attach,
      MvPolynomial.monomial d.val (⟨(P i).coeff d.val,mem d.val d.property⟩ : B),?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact (Finset.sum_attach (P i).support
      (fun d => MvPolynomial.monomial d ((P i).coeff d))).trans (MvPolynomial.as_sum (P i)).symm
#print axioms transport_preimage_models
end Q484.Crystal
