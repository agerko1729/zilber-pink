import ZilberPink.PoleSpectrumConstruct

/-!
# Finitely many eligible patterns on each arithmetic closure of real sites
-/

namespace ZilberPink.ScottMotion.RealSites.PoleData

open Set Function Coordinates Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneFlag PathCover
noncomputable section

variable {n r : ℕ}

open AffineLine
variable {P : Finset ℂ} {V : Variation (model P) r}

abbrev Shape (n : ℕ) := Σ t : Fin (n+1), Pattern n t.val

structure Entry (K : Set (Vec n)) (p : Pattern n r) where
  x : Vec n
  closure_eq : parameterClosure x = K
  distinct : Injective x
  spaced : Config (1/(1+(r:ℝ))) (Finset.univ.image x)
  inputs : ∀ i j k t, x (p.2 i j k t) ≠ 0
  P : Finset ℂ
  sites_eq : p.sites x = P
  V : Variation (model P) r
  primitive : Sigma.mk r V ∈ primitiveList P
  equation_eq : p.system x = fun z => system (equation V).d P.card ((equation V).w,z)

theorem exists_entry (h : Sigma.mk r V ∈ primitiveList P) :
    ∃ n, r ≤ n ∧ ∃ (K : Set (Vec n)) (p : Pattern n r) (e : Entry K p),
      (⟨e.P,e.V⟩ : Σ Q, Variation (model Q) r) = ⟨P,V⟩ := by
  have ht := (mem_primitiveList V).mp h
  have hr := (primitiveList_systems h).2.1
  change r = 3 ∨ r = 6 ∨ 8 ≤ r at hr
  let C := equation V
  let D := 1/(1+(r:ℝ))
  have hp : Config D P := ⟨ht.1,ht.2.2.1⟩
  have hd : D ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  obtain ⟨n,hn,p,x,hx,hQ,hi,hp,he⟩ := hp.exists_pattern (by unfold D;positivity) hd (by omega) (matrixPart C.w)
  have hf : p.system x = fun z => system C.d P.card (C.w,z) := by
    rw [he]
    funext z
    rw [system,C.denominator,eval_polePolynomial]
  exact ⟨n,hn,_,p,⟨x,rfl,hx,hQ,hi,P,hp,V,h,hf⟩,rfl⟩

abbrev Cases (K : Set (Vec n)) := {s : Shape n // Nonempty (Entry K s.2)}

def select {K : Set (Vec n)} (a : Cases K) : Entry K a.val.2 := a.property.some

theorem finite_centers (K : Set (Vec n)) : (range (fun a : Cases K => (select a).x)).Finite :=
  finite_range _

abbrev Closures (n : ℕ) := ↥(range (parameterClosure : Vec n → Set (Vec n)))

theorem countable_closures (n : ℕ) : Countable (Closures n) := by
  haveI := Exceptions.countable_ideals (n:=n)
  let f : Ideal (MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)) → Set (Vec n) :=
    fun I => {y | I ≤ Exceptions.ideal y}
  apply Set.Countable.to_subtype
  apply (countable_range f).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨Exceptions.ideal x,Set.ext fun _ => mem_parameterClosure.symm⟩

abbrev AllCases := Σ n : ℕ, Σ K : Closures n, Cases K.val

theorem countable_cases : Countable AllCases := by
  haveI (n : ℕ) : Countable (Closures n) := countable_closures n
  haveI (n : ℕ) (K : Closures n) : Countable (Cases K.val) := by
    haveI : Finite (Cases K.val) := inferInstance
    infer_instance
  haveI (n : ℕ) : Countable (Σ K : Closures n, Cases K.val) := inferInstance
  unfold AllCases
  infer_instance

end
end ZilberPink.ScottMotion.RealSites.PoleData
