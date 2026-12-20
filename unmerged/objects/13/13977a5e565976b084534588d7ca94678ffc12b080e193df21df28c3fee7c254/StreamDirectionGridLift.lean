import Q484.SingleCrystal.StreamDirectionGridEval
import Q484.SingleCrystal.StreamDirectionGridAnchor
import Q484.JointCrystal.ManyDirectionNodeTrue
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {K S I J : Type} [Field K] [NumberField K] {d D : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 ↪ MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D)

def streamDirectionLift (S J : Type) : S × Fin 5 ↪ MarkParam (S × Fin 5) J :=
  ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

def streamDirectionProject (x : MarkParam I J → Fin (D+1)) : ManyNode S D :=
  fun i j => x (lift (i,j))

theorem streamDirectionProject_surj :
    Function.Surjective (streamDirectionProject (D:=D) lift) := by
  intro y
  refine ⟨Function.extend lift (fun t => y t.1 t.2) (fun _ => 0),?_⟩
  funext i j
  exact lift.injective.extend_apply _ _ (i,j)

theorem streamDirectionGrid_nodes (x : MarkParam I J → Fin (D+1)) (ψ : K →+* ℂ) :
    let y := streamDirectionProject lift x
    (fun i => ψ (eval (fun j => gridNode K (x j)) ((streamDirectionGrid h lift r p a K).coeff i))) =
      fun i => polyH (2*r) (tensorPower (2*r)) (manyJetBlock (manyNodeMatrix ℂ y))
        (manyJetBlock (manyNodeMatrix ℂ a)) (manyDirection S ℂ)
        (manyGridValue p y) (manyGridValue p a) (h ∘ i) := by
  intro y
  refine streamDirectionGrid_eval h lift r p a y _ ?_ ψ
  intro j
  simp [manyNaturalPoint,y,streamDirectionProject,gridNode]

theorem streamDirectionGrid_receiving {E : Type} [Field E] [CharZero E]
    (B : S → Frame E) (hb : ∀ i, (B i).det = 1) (hz : aeval (manyEntries Empty.elim B) p = 0) :
    ∃ z : MarkParam I J → E, (∀ i, fiveShears (fun j => z (lift (i,j))) = B i) ∧
      ∀ (τ : K →+* E) (i : Fin (2*r) → Fin d),
        eval z (MvPolynomial.map τ ((streamDirectionGrid h lift r p a K).coeff i)) =
          τ (pureCoordinates (2*r) (manyDirection S K ∘ h) i) := by
  obtain ⟨u,hu,he⟩ := manyDirectionNodeTrue h r p a lift (K:=K) B hb hz
  let z := Function.extend lift u (fun _ => (0:E))
  have hzu : z ∘ lift = u := by
    funext j
    exact lift.injective.extend_apply u (fun _ => (0:E)) j
  refine ⟨z,?_,?_⟩
  · intro i
    have hzi : (fun j => z (lift (i,j))) = fun j => u (i,j) := funext fun j => congrFun hzu (i,j)
    rw [hzi,hu]
  · intro τ i
    rw [streamDirectionGrid_coeff]
    exact he τ z hzu i

#print axioms streamDirectionProject_surj
#print axioms streamDirectionGrid_nodes
#print axioms streamDirectionGrid_receiving
end Q484.CompareFull
