import Q484.JointCrystal.ManyPairSymbolicJet
import Q484.JointCrystal.ManyPairSymbolicW
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.HeightFull Q484.Height.MarkedProjection Q484.Crystal
open Q484.Mixed MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {L F E V U : Type} [Field L] [Field F] [Algebra L F] [Field E] {d : ℕ}

theorem manyPairReceiveEval {T P : Type} [Fintype T] [Fintype P]
    (den : T → P) (W : Fin d → T × P → MvPolynomial (T × P) (MvPolynomial V F))
    (q : U → MvPolynomial (T × P) L) (p : T → P → F) (σ : F →+* E) (z : V → E)
    (A : Fin d → T × P → MvPolynomial (T × P) E)
    (hw : ∀ i j, MvPolynomial.map (eval₂Hom σ z) (W i j) = A i j)
    (u : U) (k : Fin d → ℕ) :
    eval z (MvPolynomial.map σ (manyPairSymbolicJet den W q p u k)) =
      jetAtPoint den A (fun v => MvPolynomial.map (σ.comp (algebraMap L F)) (q v))
        (fun i j => σ (p i j)) u k := by
  rw [← eval₂_eq_eval_map]
  change eval₂Hom σ z _ = _
  unfold manyPairSymbolicJet jetAtPoint
  have hh : (∀ t, σ (p t (den t)) ≠ 0) ↔ ∀ t, p t (den t) ≠ 0 := by simp
  split
  · rename_i hp
    rw [if_pos (hh.mpr hp)]
    have hq : (eval₂Hom σ z).comp (C.comp (algebraMap L F)) = σ.comp (algebraMap L F) := by
      ext x
      simp
    rw [chosenSymbolicJet_eval]
    simp only [hw,map_map,hq,Function.comp_def,eval₂Hom_C,map_div₀]
    rfl
  · rename_i hp
    rw [if_neg (mt hh.mp hp),map_zero]

variable {S : Type} [Fintype S] [DecidableEq S] [CharZero L] [CharZero E]
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (lift : S × Fin 5 → V)
    (σ : F →+* E) (g₂ : Option S × Fin 2 → L) (B : S → Q484.CrystalFull.Frame E)
    (z : V → E) (hz : ∀ i, fiveShears (fun j => z (lift (i,j))) = B i)

def manyPairReceiveFrame (l : Fin d) :
    Frame (fun _ : Option S × Fin 2 => Empty) E :=
  ⟨0,fun i => (manyJetBlock B).submatrix h h (h.symm (i.1,0,i.2)) l,
    fun i => (manyJetBlock B).submatrix h h (h.symm (i.1,1,i.2)) l,fun _ j => Empty.elim j⟩

include hz in
theorem manyPairReceiveW (l : Fin d) (j : Unit × P (fun _ : Option S × Fin 2 => Empty)) :
    MvPolynomial.map (eval₂Hom σ z) (manyPairSymbolicW h lift F g₂ l j) =
      frameManyW (fun i => σ (algebraMap L F (g₂ i))) (fun _ j => Empty.elim j)
        (manyPairReceiveFrame h B l) j := by
  have he (i : Fin d) :
      eval₂Hom σ z (MvPolynomial.map (algebraMap L F) (streamDirectionSymbol h lift L i l)) =
        (manyJetBlock B).submatrix h h i l := by
    have hr : (σ.comp (algebraMap L F)).comp (algebraMap ℚ L) = algebraMap ℚ E :=
      Subsingleton.elim _ _
    have a := congrArg (fun M : Matrix (Fin d) (Fin d) E => M i l)
      (streamDirectionSymbol_eval h lift z)
    rw [funext hz] at a
    change eval₂ σ z (MvPolynomial.map (algebraMap L F) (streamDirectionSymbol h lift L i l)) = _
    rw [eval₂_eq_eval_map,map_map]
    simpa only [streamDirectionSymbol,Matrix.map_apply,map_rename,map_map,hr] using a
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameManyW,manyPairSymbolicW]
  · simp [frameManyW,manyPairSymbolicW,manyPairReceiveFrame]
  · fin_cases r <;> simp [frameManyW,manyPairSymbolicW,manyPairReceiveFrame,he,map_ofNat]
  · exact Empty.elim j

include hz in
theorem manyPairReceiveJet
    (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    (p : Unit → P (fun _ : Option S × Fin 2 => Empty) → F) (u : U) (k : Fin d → ℕ) :
    let labels := fun _ : Option S × Fin 2 => Empty
    eval z (MvPolynomial.map σ (manyPairSymbolicJet (denom labels)
      (manyPairSymbolicW h lift F g₂) q p u k)) =
      jetAtPoint (denom labels)
        (fun l => frameManyW (fun i => σ (algebraMap L F (g₂ i))) (fun _ j => Empty.elim j)
          (manyPairReceiveFrame h B l))
        (fun v => MvPolynomial.map (σ.comp (algebraMap L F)) (q v))
        (fun i j => σ (p i j)) u k :=
  manyPairReceiveEval _ _ _ _ σ z _ (manyPairReceiveW h lift σ g₂ B z hz) u k

theorem manyPairReceivePoint (hinj : Function.Injective lift) (hb : ∀ i, (B i).det = 1)
    (rest : V → E) :
    ∃ z : V → E, (∀ i, fiveShears (fun j => z (lift (i,j))) = B i) ∧
      ∀ j, j ∉ Set.range lift → z j = rest j := by
  choose t ht using fun i => fiveShears_surj (B i) (hb i)
  let u := fun a : S × Fin 5 => t a.1 a.2
  refine ⟨Function.extend lift u rest,?_,?_⟩
  · intro i
    rw [show (fun j => Function.extend lift u rest (lift (i,j))) = t i from
      funext fun j => hinj.extend_apply u rest (i,j)]
    exact ht i
  · intro j hj
    simp [Function.extend,show ¬ ∃ t, lift t = j from hj]

include hz in
theorem manyPairReceiveIncl {E' : Type} [Field E'] (incl : E →+* E') (i : S) :
    fiveShears (fun j => (incl ∘ z) (lift (i,j))) = (B i).map incl := by
  rw [← hz i]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [fiveShears,upperShear,lowerShear,Matrix.mul_apply,Fin.sum_univ_two]

#print axioms manyPairReceivePoint
#print axioms manyPairReceiveIncl
#print axioms manyPairReceiveJet
end
end Q484.JointCrystal



