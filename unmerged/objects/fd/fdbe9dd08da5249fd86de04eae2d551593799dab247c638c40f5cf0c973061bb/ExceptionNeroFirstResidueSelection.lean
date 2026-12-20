import Q484.CrystalFull.TransportReferencePreimageMap
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
theorem firstResidueSelection {O F G : Type u} [CommRing O] [Field F] [Field G]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    {ι σ : Type*} [Finite ι] (ρ : O →+* F) (sur : Function.Surjective ρ)
    (j : F →+* G) (s : Finset O) (ζ : F) (V : ι → MvPolynomial σ F) :
    ∃ k : Subfield G, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp ρ) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (j.comp ρ) k) ∧ j ζ ∈ k ∧
      ∃ T : ι → MvPolynomial σ k, ∀ i, MvPolynomial.map j (V i) =
        MvPolynomial.map k.subtype (T i) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨k,fin,onto,hs,ht⟩ := transport_preimage_embedded (p:=p) ρ sur j s
    (insert ζ (Finset.univ.biUnion fun i => (V i).coeffs))
  have mem (i : ι) (d : σ →₀ ℕ) (hd : d ∈ (V i).support) : j ((V i).coeff d) ∈ k :=
    ht _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩))
  refine ⟨k,fin,onto,hs,ht _ (Finset.mem_insert_self _ _),
    fun i => ∑ d ∈ (V i).support.attach,
      monomial d.val (⟨j ((V i).coeff d.val),mem i d.val d.property⟩ : k),?_⟩
  intro i
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  have h := congrArg (MvPolynomial.map j) (MvPolynomial.as_sum (V i))
  rw [map_sum] at h
  simp only [MvPolynomial.map_monomial] at h
  exact h.trans (Finset.sum_attach (V i).support
    (fun d => MvPolynomial.monomial d (j ((V i).coeff d)))).symm

theorem firstResidueCompat {S R k G : Type*} [CommRing S] [CommRing R] [Field k] [Field G]
    {ι σ : Type*} (δ : S →+* k) (sur : Function.Surjective δ)
    (f : S →+* R) (red : R →+* G) (ε : k →+* G)
    (compat : ∀ x, ε (δ x) = red (f x)) (T : ι → MvPolynomial σ k) :
    ∃ P : ι → MvPolynomial σ S, ∀ i, MvPolynomial.map δ (P i) = T i ∧
      MvPolynomial.map red (MvPolynomial.map f (P i)) = MvPolynomial.map ε (T i) := by
  choose P hP using fun i => MvPolynomial.map_surjective δ sur (T i)
  refine ⟨P,fun i => ⟨hP i,?_⟩⟩
  have eq : red.comp f = ε.comp δ := RingHom.ext fun x => (compat x).symm
  rw [← hP i, MvPolynomial.map_map, MvPolynomial.map_map, eq]

#print axioms firstResidueSelection
#print axioms firstResidueCompat
end Q484.Crystal.NeroFirstCopy
