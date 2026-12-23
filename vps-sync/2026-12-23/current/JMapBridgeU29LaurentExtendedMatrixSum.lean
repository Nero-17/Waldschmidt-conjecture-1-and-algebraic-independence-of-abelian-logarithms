import JActualAppChainLegs
import U29LaurentEvaluatedContract
import Q484.Tensor.EntryRelabel
import Q484.Spectral.ExtendedNetwork

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Polynomial
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem extendNodeSum29 {s d t : ℕ} {K : Type} [Fintype K]
    (Y : SiteTensor s d t) (Z : K → SiteTensor s d t)
    (G : K → ExtendedTensor s d t) (a b : K → ℂ)
    (hsum : Y = ∑ k, a k • (b k • Z k))
    (hg : ∀ k, extendTensor (Z k) = G k) :
    extendTensor Y = ∑ k, a k • (b k • G k) := by
  let E : SiteTensor s d t →ₗ[ℂ] ExtendedTensor s d t :=
    { toFun := extendTensor
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (k : K) : E (Z k) = G k := hg k
  change E Y = _
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, he]

/- Q484Recovery084 的接入点为 u29LaurentExtendedMatrixSum。
   由 u29_actual_laurent_nodes 的同一组 w、Zfinal 和展开等式填入 nodes。
   待 Q484Recovery082 签收后，以 actualChainMatrices29 的完整调用替换
   matrices082 并重验。083 和 084 可沿同一 A₁、A₀、P 读取各腿和求和式，
   再接 U29_z。这里不引入非零链或正 t 条件。 -/
theorem u29LaurentExtendedMatrixSum
    (matrices082 : ∀ {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]
      [DecidableEq C] [DecidableEq H] (t : ℕ) (hs : 0 < s)
      (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
      (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
      (U : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ),
      (∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
        wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
        (if decide (w j.rev = 1) then A j else B j) u v) →
      ∃ P : ∀ i, Matrix (extendedBasis s d t i)
          (∀ k : Fin t × (Fin s ⊕ Bool), chainLegDim29 hs d C H k.2 i) ℂ,
        extendTensor (chainOutput M R L) = contractSites P
          (siteProduct (d := fun k : Fin t × (Fin s ⊕ Bool) => chainLegDim29 hs d C H k.2)
            (fun k => chainLegTensor29 hs U A B L k.2)))
    {s d t A ρ : ℕ} {T I H : Type} [Fintype T]
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] (hs : 0 < s)
    (b : ℕ)
    (c' : T → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
    (P' : T → Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q' : T → Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (L' : T → Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (R' : T → Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
    (q : T → GaussianInt[X]) (Zfinal : StationStreams s d t → ℝ) :
    let N := t*(b+s*(b+b)+b)+b
    let K := (Fin (2*N+1) × Bool) × T
    let e := streamEntries s d t
    let z := fun k : K => laurentNodes N k.1.1
    let g := fun k : K => if k.1.2 then gaussianPlus else gaussianMinus
    let M := fun (k : K) w l =>
      (u29M (c' k.2) (P' k.2) (Q' k.2) w l).map (gaussianEval (g k) (2*b) (z k))
    let R := fun k : K => ((R' k.2).submatrix (u29Swap I H A) id).map (gaussianEval (g k) b (z k))
    let L := fun k : K => ((L' k.2).submatrix id (u29Swap I H A)).map (gaussianEval (g k) b (z k))
    let U := fun (k : K) j bit => (u29V (c' k.2) j bit).map (gaussianEval (g k) (2*b) (z k))
    ∀ w : Fin (2*N+1) → ℂ,
    grouped s d t (Zfinal ∘ e.symm) =
      (∑ k : K, (w k.1.1 / 2) • (gaussianEval (g k) b (z k) (q k.2) •
        chainOutput (t := t) (M k) (R k) (L k))) →
    ∃ (A₁ A₀ : K → Fin s → Matrix (I × (Fin A × H)) (I × (Fin A × H)) ℂ)
      (P : K → ∀ i, Matrix (extendedBasis s d t i)
        (∀ l : Fin t × (Fin s ⊕ Bool), chainLegDim29 hs d I (Fin A × H) l.2 i) ℂ),
      (∀ k j, (A₁ k j).rank ≤ ρ) ∧ (∀ k j, (A₀ k j).rank ≤ ρ) ∧
      (∀ k (j : Fin s) y (u v : I × (Fin A × H)), M k y j.rev.val u v =
        wireEnd u.1 v.1 * U k j (decide (y j.rev = 1)) u.2 v.2 +
        (if decide (y j.rev = 1) then A₁ k j else A₀ k j) u v) ∧
      let G := fun k : K => contractSites (P k)
        (siteProduct (d := fun l : Fin t × (Fin s ⊕ Bool) => chainLegDim29 hs d I (Fin A × H) l.2)
          (fun l => chainLegTensor29 hs (U k) (A₁ k) (A₀ k) (L k) l.2))
      (∀ k, extendTensor (chainOutput (t := t) (M k) (R k) (L k)) = G k) ∧
      extendTensor (grouped s d t (Zfinal ∘ e.symm)) =
        ∑ k : K, (w k.1.1 / 2) • (gaussianEval (g k) b (z k) (q k.2) • G k) := by
  intro N K e z g M R L U w nodes
  choose A₁ A₀ rank₁ rank₀ hm cost using fun k : K =>
    u29_laurent_evaluated_contract (t := t) hs b (c' k.2) (P' k.2) (Q' k.2)
      (L' k.2) (R' k.2) k.1.1 k.1.2
  choose P hP using fun k : K =>
    matrices082 t hs (M k) (R k) (L k) (U k) (A₁ k) (A₀ k) (hm k)
  refine ⟨A₁,A₀,P,rank₁,rank₀,hm,?_⟩
  intro G
  exact ⟨hP,extendNodeSum29 _ (fun k : K => chainOutput (t := t) (M k) (R k) (L k))
    G (fun k => w k.1.1 / 2) (fun k => gaussianEval (g k) b (z k) (q k.2)) nodes hP⟩

#print axioms u29LaurentExtendedMatrixSum
end Q484.Unnumbered20
