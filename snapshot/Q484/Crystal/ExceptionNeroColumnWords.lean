import Q484.Crystal.ExceptionNeroReverseProduct
import Q484.Crystal.ExceptionNeroEvenProducts

namespace Q484.Crystal
variable {K Ω : Type} [Field K]

noncomputable def neroColumnFactor (a b : K) (sel : Bool) (g : NeroSL K) : K :=
  if sel then a * g.val 0 0 + b * g.val 1 0 else a * g.val 0 1 + b * g.val 1 1

def neroColumnWords (K : Type) [Field K] (m : ℕ) : Set (NeroSL K → K) :=
  {f | ∃ (a b : Fin m → K) (sel : Fin m → Bool),
    f = fun g => ∏ r, neroColumnFactor (a r) (b r) (sel r) g}

theorem exceptionNeroColumnCons (a b : K) (sel : Bool) {m : ℕ}
    (w : NeroSL K → K) (hw : w ∈ Submodule.span K (neroColumnWords K m)) :
    neroColumnFactor a b sel * w ∈ Submodule.span K (neroColumnWords K (m+1)) := by
  let S := Submodule.span K (neroColumnWords K (m+1))
  let L := LinearMap.mul K (NeroSL K → K) (neroColumnFactor a b sel)
  suffices H : Submodule.span K (neroColumnWords K m) ≤ S.comap L from H hw
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,s,rfl⟩
  apply Submodule.subset_span (R := K) (s := neroColumnWords K (m+1))
  refine ⟨Fin.cons a u,Fin.cons b v,Fin.cons sel s,?_⟩
  funext g
  simp [L,Fin.prod_univ_succ]

theorem exceptionNeroColumnWords (m : ℕ) :
    Submodule.span K (exceptionFourWords (neroDropLinear K) {1} m) ≤
      Submodule.span K (neroColumnWords K m) := by
  induction m with
  | zero =>
    apply Submodule.span_le.mpr
    rintro f hf
    change f ∈ ({1} : Set (NeroSL K → K)) at hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact Submodule.subset_span ⟨0,0,fun _ => true,by ext; simp⟩
  | succ m ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,j,rfl⟩,w,hw,rfl⟩
    let a : K := if j = 0 then 1 else 0
    let b : K := if j = 0 then 0 else 1
    have e : (fun g : NeroSL K => g.val.mulVec v j) =
        v 0 • neroColumnFactor a b true + v 1 • neroColumnFactor a b false := by
      funext g
      fin_cases j <;>
        simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,a,b,neroColumnFactor] <;> ring
    change (fun g : NeroSL K => g.val.mulVec v j) * w ∈ Submodule.span K (neroColumnWords K (m+1))
    rw [e,add_mul,smul_mul_assoc,smul_mul_assoc]
    have h := ih (Submodule.subset_span hw)
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (exceptionNeroColumnCons a b true w h))
      (Submodule.smul_mem _ _ (exceptionNeroColumnCons a b false w h))

#print axioms exceptionNeroColumnWords
end Q484.Crystal
