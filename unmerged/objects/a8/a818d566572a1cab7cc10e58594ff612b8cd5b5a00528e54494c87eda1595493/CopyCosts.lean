import Q484.MixedFull.JetRowCosts

namespace Q484.Mixed
open Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical

variable {F I S E : Type} [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {q : ℕ} [Fact q.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    {J c : ℕ} {R cost recv arch : ℝ}
    {a : S → I → (Fin d → ℕ) → E → F}

theorem jetRowCosts.reindex {Ω : Type}
    (data : jetRowCosts q place J a R c cost recv arch) (f : Ω → S) :
    jetRowCosts q place J (fun u => a (f u)) R c cost recv arch := by
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,hrow,
    reg,reg',rest⟩ := data
  refine ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,?_,
    fun l u => reg l (f u),fun l u => reg' l (f u),rest⟩
  intro i
  apply (hrow i).mono _ le_rfl
  rintro z ⟨u,k,hk,m,hm⟩
  exact ⟨f u,k,hk,m,hm⟩

theorem jetRowCosts.copySnd
    (data : jetRowCosts q place J a R c cost recv arch) (α : Type) :
    jetRowCosts q place J (fun u : α × S => a u.2) R c cost recv arch :=
  data.reindex Prod.snd

#print axioms jetRowCosts.reindex
#print axioms jetRowCosts.copySnd
end Q484.Mixed
