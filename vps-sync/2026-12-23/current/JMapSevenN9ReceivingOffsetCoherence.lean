import U10SameLevelWeightedRows
import JMapSevenN9SameLevelRelabelTransfer
import Q484.Local.PlaceIndex
import Q484.Division.Receive

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical Fin.CommRing NumberField
namespace Q484.Local
open Q484.Geometry Q484.Division Q484.Readout Q484.U3Common Q484.OneEquation
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

variable {n N : ℕ} [NeZero N]
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

section
variable {D B I : Type} [Field D] [Field B] [Algebra K D] [Algebra K B]


/-- Coherence only. The centre still has to meet the required disc. -/
def N9OffsetFamily
    (σ : D →ₐ[K] B) (Q : I → E.ambientPoints D) (a : I → (Fin n → ZMod N) →+ E.ambientPoints D) (τ : I) (dτ : (Fin n → ZMod N)) : Prop :=
  let r := receivingPoints E σ
  let z := r (Q τ) - r (a τ dτ)
  ∃ d : I → (Fin n → ZMod N), (∀ i, r (Q i) - r (a i (d i)) = z) ∧ d τ = dτ ∧
    (∀ e : I → (Fin n → ZMod N), (∀ i, r (Q i) - r (a i (e i)) = z) → e = d) ∧
    (∀ i j (w : (Fin n → ZMod N)) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)), a i w = Q j - Q i →
      (∀ v, a i (T v) = a j v) →
      d i = T (d j) - w ∧
      ∀ (accept : (Option (Fin n) → A.pointsOver B) → Prop) (q : ℕ) (x : (FullGrid (Fin n) N)),
        n9Reject E σ (Q j) (a j) accept x * q =
          n9Reject E σ (Q i) (a i) accept (n9Rename T w x) * q ∧
        n9Reject E σ 0 (a j) accept x * q =
          n9Reject E σ 0 (a i) accept (n9Rename T 0 x) * q ∧
        n9Reject E σ 0 (a j) accept (discShear (d j) x) * q =
          n9Reject E σ 0 (a i) accept (discShear (d i) (n9Rename T w x)) * q) ∧
    ∀ i j k (w u : (Fin n → ZMod N)) (T U : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)),
      a i w = Q j - Q i → (∀ v, a i (T v) = a j v) →
      a j u = Q k - Q j → (∀ v, a j (U v) = a k v) →
      d i = T (U (d k) - u) - w ∧ d i = T (U (d k)) - (T u + w)

private theorem n9OffsetRejectTransfer
    (σ : D →ₐ[K] B) (Q : I → E.ambientPoints D) (a : I → (Fin n → ZMod N) →+ E.ambientPoints D) (i j : I)
    (inj : Function.Injective (a i))
    (rel : GridRelabel (Q i) (Q j) (a i) (a j))
    (w : (Fin n → ZMod N)) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N))
    (hw : a i w = Q j - Q i) (ht : ∀ v, a i (T v) = a j v)
    (d : (Fin n → ZMod N)) (accept : (Option (Fin n) → A.pointsOver B) → Prop) (q : ℕ) (x : (FullGrid (Fin n) N)) :
    n9Reject E σ (Q j) (a j) accept x * q =
      n9Reject E σ (Q i) (a i) accept (n9Rename T w x) * q ∧
    n9Reject E σ 0 (a j) accept x * q =
      n9Reject E σ 0 (a i) accept (n9Rename T 0 x) * q ∧
    n9Reject E σ 0 (a j) accept (discShear d x) * q =
      n9Reject E σ 0 (a i) accept (discShear (T d - w) (n9Rename T w x)) * q := by
  obtain ⟨shift,perm,facts⟩ :=
    n9SameLevelRelabelTransfer E σ (Q i) (Q j) (a i) (a j) rel d
  have shift_eq : shift = w := inj (facts.1.trans hw.symm)
  have change_eq : perm = T := DFunLike.ext _ _ fun v =>
    inj ((facts.2.1 v).trans (ht v).symm)
  have result := facts.2.2.2.2.2.2.2.2.2.2.2.2.2 accept q x
  rw [← shift_eq, ← change_eq]
  exact result

private theorem n9MakeOffsetFamily
    (σ : D →ₐ[K] B) (Q : I → E.ambientPoints D) (a : I → (Fin n → ZMod N) →+ E.ambientPoints D)
    (bij : ∀ i, Function.Bijective (gridPoint (Q i) (a i)))
    (rel : ∀ i j, GridRelabel (Q i) (Q j) (a i) (a j))
    (τ : I) (dτ : (Fin n → ZMod N)) : N9OffsetFamily E σ Q a τ dτ := by
  have inj (i : I) : Function.Injective (a i) := by
    intro b c h
    have eq : gridPoint (Q i) (a i) (0,b,0) = gridPoint (Q i) (a i) (0,c,0) := by
      apply Subtype.ext
      simp only [gridPoint,h]
    exact congrArg (fun x : (FullGrid (Fin n) N) => x.2.1) ((bij i).1 eq)
  let r := receivingPoints E σ
  let centre := fun i v => r (Q i) - r (a i v)
  have unique (i : I) : Function.Injective (centre i) := by
    intro b c h
    apply inj i
    apply receivingPoints_injective E σ
    change r (Q i) - r (a i b) = r (Q i) - r (a i c) at h
    exact sub_right_injective h
  have ex (i : I) : ∃ v, centre i v = centre τ dτ := by
    obtain ⟨w,T,h⟩ := n9SameLevelRelabelTransfer E σ (Q i) (Q τ) (a i) (a τ) (rel i τ) dτ
    exact ⟨T dτ - w,h.2.2.2.2.1⟩
  choose d hd using ex
  have changeRow (i j : I) (w : (Fin n → ZMod N)) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N))
      (hw : a i w = Q j - Q i) (ht : ∀ v, a i (T v) = a j v) :
      d i = T (d j) - w := by
    apply unique i
    refine (hd i).trans ((hd j).symm.trans ?_)
    change r (Q j) - r (a j (d j)) = r (Q i) - r (a i (T (d j) - w))
    rw [map_sub (a i),ht,hw,map_sub r,map_sub r]
    abel
  refine ⟨d,hd,unique τ (hd τ),?_,?_,?_⟩
  · intro e he
    exact funext fun i => unique i ((he i).trans (hd i).symm)
  · intro i j w T hw ht
    have eq := changeRow i j w T hw ht
    refine ⟨eq,?_⟩
    intro accept q x
    rw [eq]
    exact n9OffsetRejectTransfer E σ Q a i j (inj i) (rel i j) w T hw ht (d j) accept q x
  · intro i j k w u T U hw ht hu hv
    have eq := (changeRow i j w T hw ht).trans
      (congrArg (fun v => T v - w) (changeRow j k u U hu hv))
    refine ⟨eq,eq.trans ?_⟩
    rw [map_sub]
    abel
end

theorem n9ReceivingOffsetCoherence [NumberField K] [Algebra K ℂ]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] (R : E.points) (per : Periods E R n)
    (L : IntermediateField K Ω) [NumberField L] (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ i : ↥reps, U10PeriodRow E Ω R per N L i.val (Q i) (a i))
    (rel : ∀ i j, GridRelabel (Q i) (Q j) (a i) (a j))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (u : ↥(receivingPlaces L v₀)) (τ : ↥reps) (dτ : (Fin n → ZMod N)) :
    let v := (receivingIndex L v₀).symm u
    let B := receiveField L p v₀ v
    letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] B := { algebraMap L B with commutes' := fun _ => rfl }
    N9OffsetFamily E σ Q a τ dτ := by
  let v := (receivingIndex L v₀).symm u
  let B := receiveField L p v₀ v
  letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  exact n9MakeOffsetFamily E (D := L) (B := B)
    { algebraMap L B with commutes' := fun _ => rfl } Q a
    (fun i => (rows i).2.1) rel τ dτ

#print axioms n9ReceivingOffsetCoherence
end
end Q484.Local
