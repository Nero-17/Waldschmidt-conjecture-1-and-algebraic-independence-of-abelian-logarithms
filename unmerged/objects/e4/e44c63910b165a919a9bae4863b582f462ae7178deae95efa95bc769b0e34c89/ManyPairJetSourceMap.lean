import Q484.JointCrystal.ManyPairJetSourceEval
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection MvPolynomial
noncomputable section
variable {ι F K : Type} [Field F] [Field K]
local notation "Vars" => (Unit × P (fun _ : Option ι × Fin 2 => Empty))
local notation "Axis" => ((Option ι × Fin 2) × Fin 3)

theorem manyPairJetSource_map (τ : F →+* K) (p : MvPolynomial Vars F) :
    manyPairJetSource (MvPolynomial.map τ p) = MvPolynomial.map τ (manyPairJetSource p) := by
  have h (j : Vars) : MvPolynomial.map τ (manyPairJetSourceVar j) = manyPairJetSourceVar (F:=K) j := by
    rcases j with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
    · simp [manyPairJetSourceVar]
    · simp [manyPairJetSourceVar]
    · simp [manyPairJetSourceVar]
    · exact Empty.elim j
  unfold manyPairJetSource
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,hp,map_X,aeval_X,h]

theorem manyPairJetSource_rename (f : MvPolynomial Axis F) :
    manyPairJetSource (rename (manyPairJetRename ι) f) = f := by
  have h (j : Axis) : manyPairJetSourceVar (F:=F) (manyPairJetRename ι j) = X j := by
    rcases j with ⟨i,r⟩
    fin_cases r <;> rfl
  unfold manyPairJetSource
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,hp,rename_X,aeval_X,h]

#print axioms manyPairJetSource_map
#print axioms manyPairJetSource_rename
end
end Q484.JointCrystal
