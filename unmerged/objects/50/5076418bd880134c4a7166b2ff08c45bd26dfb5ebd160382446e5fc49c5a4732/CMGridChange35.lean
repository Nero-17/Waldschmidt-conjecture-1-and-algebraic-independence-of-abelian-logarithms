import Q484.SignedFull.CMTripleBasis22
import Q484.SignedFull.Family
import Q484.Signed.CMActualGrid
import Q484.Signed.CMTriple

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmGridChangePrime35 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cmGridChange35 {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (hv : ∀ i, LinearIndependent ℚ (fun j => rationalTensor _ (v i j))) :
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m →
      ∃ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) ∧
        ∀ (t : (Σ i, ι i) → K) (mixed : PairIndex (Σ i, ι i) → K) (b : F),
          let Q := fun a : Σ i, ι i => ((R a.1).l : K) * (R a.1).q (v a.1 a.2)
          ∃ z : PairIndex (Σ i, ι i) → K,
          (∀ e, e.val.1.1 ≠ e.val.2.1 → z e = mixed e) ∧
          (∀ i a c,
            let e := (pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)
            let S := fun w => bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
              (((R i).l : K) * (R i).q (m • w))
            z e = bernardiUpperLog g ((d i (v i a + v i c) : K) * S (v i a) * S (v i c) /
              ((d i (v i a) : K) * (d i (v i c) : K) * S (v i a + v i c))) +
              t e.val.1 * ((m : K) * Q e.val.2) +
              (b : K) * ((m : K) * Q e.val.1) * ((m : K) * Q e.val.2)) ∧
          ∀ (H : ∀ i, Sym2 (ι i) → K) (U : Matrix (Fin 2) (Fin 2) ℂ),
          (∀ i a c, H i s(a,c) = heightPolar (R i).height (v i a) (v i c)) →
          HasMarkedGrids U (Sum.elim
            (fun a : (Σ i, ι i) × Fin 2 => if a.2 = 0 then (m : K) * Q a.1 else t a.1) z) →
          ∀ (C : Matrix (Fin 2) (Fin 2) K), Algebra.trdeg F (matrixField F C) ≤ 1 →
            let M := algebraicClosure (matrixField F C) K
            FamilyConclusions (F := F) C (fun i => (R i).q ∘ v i) H ∧
            ∀ {i j : I} {A : Submodule M (ι i → M)} {B : Submodule M (ι j → M)}
              {κ τ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
              [Fintype τ] [DecidableEq τ] [Nonempty τ]
              (a : Module.Basis κ M A) (b' : Module.Basis τ M B) {c e : M},
              cmFormValue (cmColumns a) c ((R i).q ∘ v i) (H i) = 0 →
              cmFormValue (cmColumns b') e ((R j).q ∘ v j) (H j) = 0 →
              (⟨i,A,c⟩ : Σ k, Submodule M (ι k → M) × M) = ⟨j,B,e⟩ := by
  intro R
  obtain ⟨n,hn,all⟩ := cm_actual_grid W p K F E' D g hg ha' h1' h3' v hv
  refine ⟨n,hn,?_⟩
  intro m hm hd
  obtain ⟨d,good,fill⟩ := all m hm hd
  refine ⟨d,good,?_⟩
  intro t mixed b Q
  obtain ⟨z,cross,within,marks⟩ := fill t mixed b
  refine ⟨z,cross,within,?_⟩
  intro H U hH levels C ht M
  have hx := marks H U hH levels
  refine ⟨family_of_marks (fun i => (R i).q ∘ v i) H hx C ht,?_⟩
  let _ : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hk : Algebra.trdeg F M ≤ 1 := cm_closure_trdeg _ ht
  intro i j A B κ τ _ _ _ _ _ _ a b' c e hw hu
  exact cmTripleBasis22 (F := F) (K := M) (L := K)
    (fun i => (R i).q ∘ v i) H hx hk a b' hw hu

#print axioms cmGridChange35
end Q484.Signed
