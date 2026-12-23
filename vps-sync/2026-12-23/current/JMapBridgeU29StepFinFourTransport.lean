import Q484Recovery061
import U29ActualStepContract
import Q484.Tensor.ProbeSelectorRange
import Q484.Spectral.StepLength

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

variable {S T : Type}

private def u29Fiber (e : S ≃ T) (D : T → Type) (j : T) :
    D j ≃ incidenceBasis e (fun i => D (e i)) j := by
  let lift : D j → incidenceBasis e (fun i => D (e i)) j :=
    fun a i => cast (congrArg D i.property.symm) a
  refine Equiv.ofBijective lift ⟨?_,?_⟩
  · obtain ⟨i,rfl⟩ := e.surjective j
    intro x y h
    exact congrFun h ⟨i,rfl⟩
  · obtain ⟨i,rfl⟩ := e.surjective j
    intro z
    refine ⟨z ⟨i,rfl⟩,?_⟩
    funext a
    have ha : a = (⟨i,rfl⟩ : {r // e r = e i}) := Subtype.ext (e.injective a.property)
    subst a
    rfl

theorem u29StepCostTransport [Fintype S] [Fintype T] (e : S ≃ T)
    (D : T → Type) [∀ j, Fintype (D j)] (V : (∀ j, D j) → ℂ)
    (y : T → ℝ × ℝ) (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    {Q : OrdinarySystem T} {t : ℝ} (normal : ProbeNormal f.cost y Q t) :
    f.cost T y D V = f.cost S (fun i => y (e i)) (fun i => D (e i))
      (fun z => V (Equiv.piCongrLeft D e z)) := by
  let W := fun z => V (Equiv.piCongrLeft D e z)
  by_cases h : V = 0
  · subst V
    obtain ⟨A,hA,a,p,ha⟩ := hf
    change f.cost T y D 0 = f.cost S (fun i => y (e i)) (fun i => D (e i)) 0
    rw [ha.value,ha.value,hA.1.zero,hA.1.zero,mul_zero]
  have hw : W ≠ 0 := by
    intro hz
    apply h
    funext z
    obtain ⟨v,rfl⟩ := (Equiv.piCongrLeft D e).surjective z
    exact congrFun hz v
  change f.cost T y D V = f.cost S (fun i => y (e i)) (fun i => D (e i)) W
  rw [normal.value D V h,normal.placed e _ W hw]
  apply congrArg (fun a => t * (Real.log a / Real.log 2))
  refine Eq.trans ?_ (Q.relabel (D := D) (E := incidenceBasis e (fun i => D (e i)))
    (u29Fiber e D) (incidenceTensor e (fun i => D (e i)) W))
  apply congrArg (Q.value D)
  funext z
  change V z = V (Equiv.piCongrLeft D e ((Equiv.piCongrLeft D e).symm z))
  rw [Equiv.apply_symm_apply]

def u29FourOrder : Fin 4 ≃ Bool × Bool where
  toFun := ![(false,true),(true,false),(false,false),(true,true)]
  invFun := fun b => if b.1 then (if b.2 then 3 else 1) else (if b.2 then 0 else 2)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl

def u29StepFourSites {s : ℕ} (j : Fin s) (U : ℝ) : Fin 4 → ℝ × ℝ :=
  let x := stationAbscissa s U
  let η := (U^20)⁻¹
  let a := stationPoint η (x j.rev.val)
  let b := stationPoint η (x (j.rev.val + 1))
  ![a,b,(a.1,0),(b.1,0)]

theorem u29StepFinFourTransport {s : ℕ} (j : Fin s) (U : ℝ)
    (D : Bool × Bool → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f) :
    f.cost (Bool × Bool) (fun i => extendedPosition s U (stepSite j i)) D V =
      f.cost (Fin 4) (u29StepFourSites j U) (fun i => D (u29FourOrder i))
        (fun z => V (Equiv.piCongrLeft D u29FourOrder z)) := by
  let y := fun i => extendedPosition s U (stepSite j i)
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,a,hn⟩ := net.normal f hf (Bool × Bool) y
  have sites : (fun i => y (u29FourOrder i)) = u29StepFourSites j U := by
    funext i
    fin_cases i
    · exact previousStepPosition j U false
    · rfl
    · exact previousStepPosition j U true
    · rfl
  exact (u29StepCostTransport u29FourOrder D V y f hf hn).trans
    (congrArg (fun p => f.cost (Fin 4) p (fun i => D (u29FourOrder i))
      (fun z => V (Equiv.piCongrLeft D u29FourOrder z))) sites)

variable {C H : Type}

abbrev u29FourBasis (C H : Type) (i : Fin 4) := correctionTarget C H (u29FourOrder i)

def u29FourMain (C : Type) (V : Bool → Matrix H H ℂ) :
    (∀ i, u29FourBasis C H i) → ℂ := fun z =>
  let x := Equiv.piCongrLeft (correctionTarget C H) u29FourOrder z
  wireEnd (x (true,true)) (x (false,false)) *
    V (x (true,false)).1 (x (true,false)).2 (x (false,true))

def u29FourError (b : Bool) (A : Matrix (C × H) (C × H) ℂ) :
    (∀ i, u29FourBasis C H i) → ℂ := fun z =>
  let x := Equiv.piCongrLeft (correctionTarget C H) u29FourOrder z
  if (x (true,false)).1 = b then
    A (x (true,true),(x (true,false)).2) (x (false,false),x (false,true)) else 0

theorem u29FourActual [Fintype C] [Fintype H] {s : ℕ} (j : Fin s) (r : ℝ)
    (V : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f) :
    f.cost (Bool × Bool) (fun i => extendedPosition s r (stepSite j i))
        (correctionTarget C H) (actualStep V A B) =
      f.cost (Fin 4) (u29StepFourSites j r) (fun i => correctionTarget C H (u29FourOrder i))
        (u29FourMain C V + (u29FourError false B + u29FourError true A)) := by
  refine (u29StepFinFourTransport j r (correctionTarget C H) (actualStep V A B) f hf).trans ?_
  apply congrArg (f.cost (Fin 4) (u29StepFourSites j r)
    (fun i => correctionTarget C H (u29FourOrder i)))
  funext z
  cases h : ((Equiv.piCongrLeft (correctionTarget C H) u29FourOrder z) (true,false)).1 <;>
    simp [actualStep,u29FourMain,u29FourError,h]

/-- Q484Recovery066, StationWire.contract: instantiate M,R,L with the same
chain as Z, V,A,B with its actual step blocks, and hm with the entrywise
identity at j.rev. Replace normal by targetGeometry.normal for this same f,
and hne by the nonzero chain branch (zero costs follow from hf).
At recovery061_U29_four lines 19–24 use u29FourBasis, u29FourMain and
u29FourError false/true as D,V,W₀,W₁. The endpoint factor still needs the
original local contraction in 066. Remove the chain presentation parameters
after that call is restored and recheck the resulting contract. -/
theorem u29FourContract {s d t : ℕ} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]
    (hs : 0 < s) (r : ℝ) (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (V : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (hm : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * V j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    {G : OrdinarySystem (ExtendedSites s)} {a : ℝ}
    (normal : ProbeNormal f.cost (extendedPosition s r) G a)
    (hne : chainOutput (t := t) M R L ≠ 0) :
    f.cost (ChainSites s) (fun i => extendedPosition s r (.inl i))
      (siteBasis s d t) (chainOutput M R L) ≤
      (t:ℝ) * ((∑ j : Fin s, f.cost (Fin 4) (u29StepFourSites j r)
        (fun i => correctionTarget C H (u29FourOrder i))
        (u29FourMain C (V j) + (u29FourError false (B j) + u29FourError true (A j)))) +
        f.cost (ExtendedSites s) (extendedPosition s r) (transferInput s d C H)
          (chainFactor M R L (.inr true))) := by
  have bound := (u29_actual_step_contract (f := f) hs M R L V A B hm normal hne).2
  have price (j : Fin s) := u29FourActual j r (V j) (A j) (B j) f hf
  simp only [price] at bound
  exact bound

#print axioms u29StepCostTransport
#print axioms u29StepFinFourTransport
#print axioms u29FourActual
#print axioms u29FourContract
end
end Q484.Spectral
