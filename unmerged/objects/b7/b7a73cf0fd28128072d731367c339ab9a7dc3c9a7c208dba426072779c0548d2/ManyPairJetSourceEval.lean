import Q484.JointCrystal.ManyPairJetSource
import Q484.JointCrystal.ManyPairJetRename
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Smooth MvPolynomial
noncomputable section
variable {ι F K : Type} [Field F] [Field K]
local notation "Vars" => (Unit × P (fun _ : Option ι × Fin 2 => Empty))
local notation "Axis" => ((Option ι × Fin 2) × Fin 3)

theorem manyPairJetSource_eval (p : MvPolynomial Vars F) (τ : F →+* K) {ok : Prop}
    (a : Values (F:=K) (fun _ : Option ι × Fin 2 => Empty)) (ho : ok) (ha : a.X = 0) :
    eval (fun j => ![a.W j.1,a.W' j.1,a.B j.1] j.2) (MvPolynomial.map τ (manyPairJetSource p)) =
      eval (ratio (point ok a)) (MvPolynomial.map τ p) := by
  let z : Axis → K := fun j => ![a.W j.1,a.W' j.1,a.B j.1] j.2
  have hv (i : Vars) :
      eval z (MvPolynomial.map τ (manyPairJetSourceVar i)) = ratio (point ok a) i := by
    rcases i with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
    · simp [manyPairJetSourceVar,ratio,point,denom,ho]
    · simp [manyPairJetSourceVar,ratio,point,denom,ho,coord,ha]
    · fin_cases r <;> simp [manyPairJetSourceVar,ratio,point,denom,ho,coord,z]
    · exact Empty.elim j
  change eval z _ = _
  unfold manyPairJetSource
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,aeval_X,hp,hv,map_X,eval_X]

#print axioms manyPairJetSource_eval
end
end Q484.JointCrystal
