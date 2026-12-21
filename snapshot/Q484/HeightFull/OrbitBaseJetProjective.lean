import Q484.HeightFull.OrbitBaseJetGrid

namespace Q484.Height
open Q484.Crystal
noncomputable section
set_option maxHeartbeats 2200000

variable {I E B F L : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup B]
    [Field L] [Field F] [Algebra L F] [DistribMulAction (F ≃ₐ[L] F) E]
    [DistribMulAction (F ≃ₐ[L] F) B] {N : ℕ} [NeZero N]
    (P Q : E) (hQ : N • Q = P) (fixed : ∀ g : F ≃ₐ[L] F, g • P = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))

include hQ in
theorem orbitScaledDivision (n : ℤ) (x : Col I (PairIndex I) → ZMod N) :
    N • (n • orbitMarkedPoint Q basis x) = (x .scalar).val • (n • P) := by
  rw [smul_comm N n]
  have he := orbitMarkedPoint_scale P Q hQ basis 1 x
  rw [one_smul,one_smul] at he
  rw [he,smul_comm n]

variable {T J : Type} (n : ℤ)
    (proj : ZMod N → E → (Bool → Fin 2 → B) → T → J → F)

def orbitProjectiveGrid (x : Multiplicative (Fin d → ZMod N)) : T → J → F :=
  let w := x.toAdd ∘ idx.symm
  proj (w .scalar) (n • orbitMarkedPoint Q basis w) (orbitPurePoint β w)

theorem orbitProjectiveGrid_map
    (hp : ∀ (γ : F ≃ₐ[L] F) a z Y t, ∃ u : Fˣ, ∀ j,
      γ (proj a z Y t j) = (u : F) * proj a (γ • z) (fun s i => γ • Y s i) t j)
    (γ : F ≃ₐ[L] F) (x : Multiplicative (Fin d → ZMod N)) (t : T) :
    let A := columnProduct (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) γ
    let point := orbitProjectiveGrid Q basis β idx n proj
    ∃ u : Fˣ, ∀ j, γ (point x t j) = (u : F) * point (orbitGridPerm idx A x) t j := by
  intro A point
  let y := orbitGridPerm idx A x
  let w := x.toAdd ∘ idx.symm
  have hw : y.toAdd ∘ idx.symm = A w := by
    change (A w ∘ idx) ∘ idx.symm = _
    rw [Function.comp_assoc,idx.self_comp_symm,Function.comp_id]
  have hs : (A w) .scalar = w .scalar := by
    change (columnSplit I N (A w)).1.1 = _
    rw [show (columnSplit I N (A w)).1 = _ from columnProduct_fst
      (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) γ w,
      columnLinear_apply,column_formula]
    rfl
  obtain ⟨u,hu⟩ := hp γ (w .scalar) (n • orbitMarkedPoint Q basis w) (orbitPurePoint β w) t
  refine ⟨u,fun j => ?_⟩
  change γ (proj (w .scalar) (n • orbitMarkedPoint Q basis w) (orbitPurePoint β w) t j) =
    (u:F) * proj ((y.toAdd ∘ idx.symm) .scalar) (n • orbitMarkedPoint Q basis (y.toAdd ∘ idx.symm))
      (orbitPurePoint β (y.toAdd ∘ idx.symm)) t j
  have hy : (fun s i => γ • orbitPurePoint β w s i) = orbitPurePoint β (A w) :=
    funext fun s => funext fun i => orbitPurePoint_eq P Q hQ fixed basis β γ w s i
  rw [hu,hw,hs,hy,smul_comm γ n,orbitMarkedPoint_eq P Q hQ fixed basis β γ w]

end
#print axioms orbitScaledDivision
#print axioms orbitProjectiveGrid_map
end Q484.Height
