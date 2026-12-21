import Q484.HeightFull.OrbitBaseJetProjective

namespace Q484.Height
open Q484.Crystal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I B : Type} [LinearOrder I] [AddCommGroup B] {N d : ℕ} [NeZero N]
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "Grid" => Multiplicative (Fin d → ZMod N)

private theorem zeroPair_card (a b : Fin d) (hab : a ≠ b)
    (s : Finset Grid) (h : ∀ x ∈ s, x.toAdd a = 0 ∧ x.toAdd b = 0) :
    s.card * N^2 ≤ Fintype.card Grid := by
  let f : (↥s × ZMod N × ZMod N) → Grid := fun p =>
    Multiplicative.ofAdd fun i => if i = a then p.2.1 else if i = b then p.2.2 else p.1.val.toAdd i
  have hinj : Function.Injective f := by
    rintro ⟨x,u,v⟩ ⟨y,u',v'⟩ eq
    have he (i : Fin d) : (if i = a then u else if i = b then v else x.val.toAdd i) =
        (if i = a then u' else if i = b then v' else y.val.toAdd i) :=
      congrFun (congrArg Multiplicative.toAdd eq) i
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (by simpa using he a) (by simpa [Ne.symm hab] using he b))
    change x.val.toAdd = y.val.toAdd
    funext i
    by_cases ha : i = a
    · subst i
      exact (h _ x.property).1.trans (h _ y.property).1.symm
    by_cases hb : i = b
    · subst i
      exact (h _ x.property).2.trans (h _ y.property).2.symm
    simpa [ha,hb] using he i
  simpa only [Fintype.card_prod,Fintype.card_coe,ZMod.card,pow_two] using
    Fintype.card_le_of_injective f hinj

def orbitPureZero (side : Bool) (j : Fin 2) : Finset Grid :=
  Finset.univ.filter fun x : Grid => orbitPurePoint β (x.toAdd ∘ idx.symm) side j = 0

theorem orbitPureZero_card (side : Bool) (j : Fin 2) :
    (orbitPureZero β idx side j).card * N^2 ≤ Fintype.card Grid := by
  let c : Fin 2 → Col I (PairIndex I) := if side then fun i => .moving i j else fun i => .fixed i j
  have hc : idx.symm (c 0) ≠ idx.symm (c 1) := by
    intro he
    have hh := idx.symm.injective he
    cases side <;> simp [c] at hh
  apply zeroPair_card _ _ hc
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  have hz : (β.symm (x.toAdd (idx.symm (c 0)), x.toAdd (idx.symm (c 1)))).val = 0 := by
    cases side <;> exact he
  have heq : β.symm (x.toAdd (idx.symm (c 0)), x.toAdd (idx.symm (c 1))) = 0 :=
    Subtype.ext hz
  have hp := congrArg β heq
  rw [β.apply_symm_apply,map_zero] at hp
  exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩

def orbitPureBad (side : Bool) : Finset Grid := orbitPureZero β idx side 0 ∪ orbitPureZero β idx side 1

theorem orbitPureBad_card (side : Bool) :
    (orbitPureBad β idx side).card * N^2 ≤ 2 * Fintype.card Grid := by
  refine (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans ?_
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add (orbitPureZero_card β idx side 0) (orbitPureZero_card β idx side 1)

theorem orbitPureBad_uniform {E Γ : Type} [AddCommGroup E] [Group Γ]
    [DistribMulAction Γ E] [DistribMulAction Γ B]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (P Q : E) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
    (basis : killedBy N E ≃+ TorsionCoords I N) (side : Bool) :
    let bad := orbitPureBad β idx side
    bad.card * N^2 ≤ 2 * Fintype.card Grid ∧
    ∀ x ∉ bad, ∀ g : Γ, ∀ j : Fin 2,
      let A := columnProduct (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) g
      orbitPurePoint β ((orbitGridPerm idx A x).toAdd ∘ idx.symm) side j ≠ 0 := by
  intro bad
  refine ⟨orbitPureBad_card β idx side,?_⟩
  intro x hx g j A
  have he := (orbitGridPoints_eq P Q hQ fixed basis β idx g x).2 side j
  change g • orbitPurePoint β (x.toAdd ∘ idx.symm) side j =
    orbitPurePoint β ((orbitGridPerm idx A x).toAdd ∘ idx.symm) side j at he
  rw [← he]
  intro hz
  have hzero : orbitPurePoint β (x.toAdd ∘ idx.symm) side j = 0 := by
    simpa using congrArg (fun y : B => g⁻¹ • y) hz
  have hh : x ∈ orbitPureZero β idx side j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzero⟩
  apply hx
  fin_cases j
  · exact Finset.mem_union_left _ hh
  · exact Finset.mem_union_right _ hh

theorem orbitPureBad_ratio (side : Bool) :
    ((orbitPureBad β idx side).card : ℝ) / Fintype.card Grid ≤ 2 / (N:ℝ)^2 := by
  have hN := NeZero.pos N
  have hgrid : 0 < Fintype.card Grid := Fintype.card_pos
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast orbitPureBad_card β idx side

theorem orbitPureBad_extend (side : Bool) {R : ℕ} (chart : Finset Grid)
    (hc : chart.card * (2*R^40) ≤ Fintype.card Grid) (hn : 4*R^40 ≤ N^2) :
    (chart ∪ orbitPureBad β idx side).card * R^40 ≤ Fintype.card Grid := by
  have h := (Nat.mul_le_mul_left (orbitPureBad β idx side).card hn).trans
    (orbitPureBad_card β idx side)
  refine (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans ?_
  linarith only [h,hc]

theorem orbitPureBad_all {R : ℕ} (chart : Finset Grid)
    (hc : chart.card * (2*R^40) ≤ Fintype.card Grid) (hn : 8*R^40 ≤ N^2) :
    (chart ∪ (orbitPureBad β idx false ∪ orbitPureBad β idx true)).card * R^40 ≤
      Fintype.card Grid := by
  have h (side : Bool) := (Nat.mul_le_mul_left (orbitPureBad β idx side).card hn).trans
    (orbitPureBad_card β idx side)
  refine (Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))).trans ?_
  linarith only [h false,h true,hc]

end
#print axioms orbitPureBad_uniform
#print axioms orbitPureBad_ratio
#print axioms orbitPureBad_extend
#print axioms orbitPureBad_all
end Q484.Height
