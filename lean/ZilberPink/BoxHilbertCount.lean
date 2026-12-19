import ZilberPink.KummerMass
import ZilberPink.KummerConjugates

/-!
# Counting a selected sheet among all embeddings
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Precision.LineApprox Separation

theorem count_of_moves {I A B : Type} [Finite I] [Finite B] (f : I → A) (g : I → B) (U T : Set I)
    (h : ∀ i ∈ U, ∃ m : I → I, Function.Injective m ∧ ∀ j ∈ U, f j = f i → g j = g i → m j ∈ T ∧ f (m j) = f j) :
    U.ncard ≤ T.ncard * Nat.card B := by
  classical
  let k := fun i : U => (f i.val,g i.val)
  let t := fun i => (⟨k i,Set.mem_range_self i⟩:Set.range k)
  choose x hx using fun a : Set.range k => a.property
  choose m hm he using fun a => h (x a).val (x a).2
  have hv (i : U) : m (t i) i ∈ T ∧ f (m (t i) i) = f i :=
    he _ i i.2 (congrArg Prod.fst (hx (t i)).symm) (congrArg Prod.snd (hx (t i)).symm)
  let b := fun i : U => ((⟨m (t i) i,(hv i).1⟩:T),g i)
  have hi : Function.Injective b := by
    intro i j hh
    have hu : m (t i) i = m (t j) j := congrArg (fun p => p.1.val) hh
    have hv' : f i = f j := (hv i).2.symm.trans ((congrArg f hu).trans (hv j).2)
    have hs : g i = g j := congrArg Prod.snd hh
    have ht : t i = t j := Subtype.ext (Prod.ext hv' hs)
    rw [ht] at hu
    exact Subtype.ext (hm _ hu)
  simpa using Nat.card_le_card_of_injective b hi

variable {E F K : CoeffField} [NumberField E] [NumberField F] [NumberField K] {q : ℕ}
variable (hE : E ≤ F) (h : F ≤ K) (x : Fin q → K) (S : Finset (Coordinates.Vec q))

theorem mass_of_moves (T : Set (Coordinates.Vec q))
    (hs : ∀ σ : ℂ ≃+* ℂ, (∀ a : F, σ (a:ℂ) = a) → σ ∘ (algebraMap K ℂ ∘ x) ∈ S)
    (ht : ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) → ∃ τ : ℂ ≃+* ℂ, (∀ a : F, τ (a:ℂ) = a) ∧
      σ ∘ τ ∘ (algebraMap K ℂ ∘ x) ∈ T) :
    1 ≤ mass {u : K →+* ℂ | u.comp (IntermediateField.inclusion (hE.trans h)).toRingHom = algebraMap E ℂ ∧ u ∘ x ∈ T} * (Module.finrank ℚ E * S.card : ℕ) := by
  classical
  let e := (IntermediateField.inclusion h).toRingHom
  let f := fun u : K →+* ℂ => u.comp e
  choose σ hσ using fun u : F →+* ℂ => aut_embeddings (algebraMap F ℂ) u
  let y := fun u : K →+* ℂ => (σ (f u)).symm ∘ u ∘ x
  have hy (u) : y u ∈ S := by
    obtain ⟨v,hv⟩ := aut_embeddings (algebraMap K ℂ) ((σ (f u)).symm.toRingHom.comp u)
    have he : v ∘ (algebraMap K ℂ ∘ x) = y u := funext fun j => hv (x j)
    rw [← he]
    apply hs
    intro a
    apply (σ (f u)).injective
    change σ (f u) (v (algebraMap K ℂ (e a))) = σ (f u) (algebraMap F ℂ a)
    rw [hv,hσ]
    exact RingEquiv.apply_symm_apply _ _
  let g := fun u => (⟨y u,hy u⟩:S)
  let ec := (IntermediateField.inclusion (hE.trans h)).toRingHom
  let U := {u : K →+* ℂ | u.comp ec = algebraMap E ℂ}
  let R := {u ∈ U | u ∘ x ∈ T}
  have hc : U.ncard ≤ R.ncard * Nat.card S := by
    apply count_of_moves f g U R
    intro u hu
    obtain ⟨v,hv⟩ := aut_embeddings (algebraMap K ℂ) u
    have hvE (a : E) : v (a:ℂ) = a := (hv (ec a)).trans (DFunLike.congr_fun hu a)
    obtain ⟨τ,hτ,hm⟩ := ht v hvE
    let p := v.symm.trans (τ.trans v)
    let m := fun w : K →+* ℂ => p.toRingHom.comp w
    have he (a : K) : m u a = v (τ (a:ℂ)) := by
      change v (τ (v.symm (u a))) = _
      rw [← hv,RingEquiv.symm_apply_apply]
      rfl
    refine ⟨m,fun a b h => RingHom.ext fun x => p.injective (DFunLike.congr_fun h x),fun w hw hf hg => ?_⟩
    have hx : w ∘ x = u ∘ x := by
      have hh : y w = y u := congrArg Subtype.val hg
      unfold y at hh
      rw [hf] at hh
      exact funext fun j => (σ (f u)).symm.injective (congrFun hh j)
    constructor
    · have hh : m w ∘ x = v ∘ τ ∘ (algebraMap K ℂ ∘ x) := funext fun j =>
        (congrArg p (congrFun hx j)).trans (he (x j))
      refine ⟨RingHom.ext fun a => ?_,hh.symm ▸ hm⟩
      have hwa : w (ec a) = u (ec a) := (DFunLike.congr_fun hw a).trans (DFunLike.congr_fun hu a).symm
      change p (w (ec a)) = (a:ℂ)
      rw [hwa,show p (u (ec a)) = v (τ (a:ℂ)) from he (ec a),show τ (a:ℂ) = a from hτ ⟨a,hE a.2⟩,hvE]
    rw [hf]
    apply RingHom.ext
    intro a
    have hh : w (e a) = u (e a) := DFunLike.congr_fun hf a
    change p (w (e a)) = u (e a)
    rw [hh,show p (u (e a)) = v (τ (a:ℂ)) from he (e a),hτ]
    exact hv (e a)
  have : Nonempty (K →+* ℂ) := ⟨algebraMap K ℂ⟩
  have hd : 0 < (Nat.card (K →+* ℂ):ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [mass,div_mul_eq_mul_div,le_div_iff₀ hd,one_mul]
  have hn : U.ncard * Module.finrank ℚ E = Nat.card (K →+* ℂ) := count_embedding (hE.trans h) (algebraMap E ℂ)
  have hh : Nat.card (K →+* ℂ) ≤ R.ncard * (Module.finrank ℚ E * S.card) := by
    rw [← hn]
    simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (Module.finrank ℚ E) hc
  exact_mod_cast hh

end
end ZilberPink.BoxHilbert
