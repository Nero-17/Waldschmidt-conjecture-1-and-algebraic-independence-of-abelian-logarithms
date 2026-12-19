import Q484.CrystalFull.TransportTorsorJointPreimage27
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u

theorem firstJointTwoLayers27 {O O₂ κ : Type u}
    [CommRing O] [CommRing O₂] [Field κ]
    (δ : O →+* κ) (δ₂ : O₂ →+* κ)
    (s : Function.Surjective δ) (s₂ : Function.Surjective δ₂)
    (k : Subfield κ) (v : Fin 4 → MvPolynomial (Fin 2) k) :
    ∃ (P : Fin 4 → MvPolynomial (Fin 2) O) (P₂ : Fin 4 → MvPolynomial (Fin 2) O₂),
      ∀ (A B : Type u) [CommRing A] [CommRing B]
        (a : O →+* A) (b : O₂ →+* B)
        (r : A →+* κ) (t : B →+* κ),
        r.comp a = δ → t.comp b = δ₂ →
        ∀ i, map r (map a (P i)) = map (algebraMap k κ) (v i) ∧
          map t (map b (P₂ i)) = map (algebraMap k κ) (v i) ∧
          ∀ (L : Type u) [Field L] (j : κ →+* L),
            map (j.comp r) (map a (P i)) = map (j.comp t) (map b (P₂ i)) := by
  choose P hp using fun i => MvPolynomial.map_surjective δ s (map (algebraMap k κ) (v i))
  choose P₂ hq using fun i => MvPolynomial.map_surjective δ₂ s₂ (map (algebraMap k κ) (v i))
  refine ⟨P,P₂,?_⟩
  intro A B _ _ a b r t hr ht i
  have h : map r (map a (P i)) = map (algebraMap k κ) (v i) := by
    rw [MvPolynomial.map_map,hr,hp]
  have h₂ : map t (map b (P₂ i)) = map (algebraMap k κ) (v i) := by
    rw [MvPolynomial.map_map,ht,hq]
  refine ⟨h,h₂,?_⟩
  intro L _ j
  have eq := congrArg (MvPolynomial.map j) (h.trans h₂.symm)
  calc
    _ = map j (map r (map a (P i))) := by conv_rhs => rw [MvPolynomial.map_map]
    _ = map j (map t (map b (P₂ i))) := eq
    _ = _ := by conv_lhs => rw [MvPolynomial.map_map]

#print axioms firstJointTwoLayers27
end Q484.Crystal.NeroFirstCopy
