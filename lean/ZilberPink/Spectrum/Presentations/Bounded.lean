import ZilberPink.Spectrum.Presentations.Asymptotic
import ZilberPink.VolumeThreshold
import Mathlib.Tactic.Abel

/-!
# The bounded part of a shifted lattice

Subtract the volume of an anchor before taking the real limit.
No bound on the volume of the anchor itself is needed.
See §B3 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
variable {α : Type*}

structure Shifted (L : Ultrafilter α) (X : Type*) [Lattice X] where
  v : X → Asymptotic (L : Filter α)
  mono : Monotone v
  val : ∀ x y, v (x ⊔ y) + v (x ⊓ y) = v x + v y
  sh : ℝ → X ≃o X
  zero : ∀ x, sh 0 x = x
  add : ∀ a b x, sh a (sh b x) = sh (a+b) x
  order : ∀ x, Monotone (fun a => sh a x)
  unit : ∀ a x, v (sh a x) = v x + Asymptotic.const (L : Filter α) a

namespace Shifted
variable {L : Ultrafilter α} {X : Type*} [Lattice X] (T : Shifted L X) (O : X)
local notation "c" => Asymptotic.const (L : Filter α)

abbrev Bounded := {x : X // ∃ a b : ℝ, T.sh a O ≤ x ∧ x ≤ T.sh b O}

def anchor : T.Bounded O := ⟨O,0,0,(T.zero O).le,(T.zero O).ge⟩

instance : Lattice (T.Bounded O) := by
  refine Subtype.lattice ?_ ?_
  · rintro x y ⟨a,b,h₁,h₂⟩ ⟨e,f,_,h₄⟩
    exact ⟨a,max b f,h₁.trans le_sup_left,
      sup_le (h₂.trans (T.order O (le_max_left _ _))) (h₄.trans (T.order O (le_max_right _ _)))⟩
  · rintro x y ⟨a,b,h₁,h₂⟩ ⟨e,f,h₃,_⟩
    exact ⟨min a e,b,le_inf ((T.order O (min_le_left _ _)).trans h₁)
      ((T.order O (min_le_right _ _)).trans h₃),inf_le_left.trans h₂⟩

private def move (a : ℝ) (x : T.Bounded O) : T.Bounded O := ⟨T.sh a x.val,by
  obtain ⟨b,d,hb,hd⟩ := x.property
  refine ⟨a+b,a+d,?_,?_⟩ <;> rw [← T.add]
  · exact (T.sh a).monotone hb
  exact (T.sh a).monotone hd⟩

def shift (a : ℝ) : T.Bounded O ≃o T.Bounded O where
  toFun := T.move O a
  invFun := T.move O (-a)
  left_inv x := Subtype.ext (by simp [move,T.add,T.zero])
  right_inv x := Subtype.ext (by simp [move,T.add,T.zero])
  map_rel_iff' := (T.sh a).le_iff_le

private theorem exists_value (x : T.Bounded O) : ∃ r : ℝ, T.v x.val - T.v O = c r := by
  obtain ⟨a,b,ha,hb⟩ := x.property
  apply Asymptotic.exists_limit L _ (a:=a) (b:=b)
  · rw [le_sub_iff_add_le',← T.unit]
    exact T.mono ha
  rw [sub_le_iff_le_add',← T.unit]
  exact T.mono hb

private def value (x : T.Bounded O) := (T.exists_value O x).choose

private theorem const_value (x : T.Bounded O) : c (T.value O x) = T.v x.val - T.v O :=
  (T.exists_value O x).choose_spec.symm

/-- Real valuation and cofinal shifts on the bounded part. -/
def volume : Transport.Volume (T.Bounded O) where
  v := T.value O
  mono x y h := by
    rw [← Asymptotic.const_le (L : Filter α),const_value,const_value]
    exact sub_le_sub_right (T.mono h) _
  valuation x y := by
    apply Asymptotic.const_injective (L : Filter α)
    simp only [map_add,const_value]
    rw [sub_add_sub_comm,sub_add_sub_comm]
    exact congrArg (· - (T.v O + T.v O)) (T.val x.val y.val)
  sh := T.shift O
  zero x := Subtype.ext (T.zero x.val)
  add a b x := Subtype.ext (T.add a b x.val)
  order x a b h := T.order x.val h
  unit a x := by
    apply Asymptotic.const_injective (L : Filter α)
    rw [map_add,const_value,const_value]
    change T.v (T.sh a x.val) - T.v O = _
    rw [T.unit]
    abel
  cover x y := by
    obtain ⟨_,b,_,hb⟩ := x.property
    obtain ⟨a,_,ha,_⟩ := y.property
    refine ⟨b-a,hb.trans ?_⟩
    have h := (T.sh (b-a)).monotone ha
    rwa [T.add,sub_add_cancel] at h

theorem const_volume (x : T.Bounded O) : c ((T.volume O).v x) = T.v x.val - T.v O :=
  T.const_value O x

@[simp] theorem volume_anchor : (T.volume O).v (T.anchor O) = 0 := by
  apply Asymptotic.const_injective (L : Filter α)
  rw [const_volume,map_zero]
  exact sub_self _

theorem const_gain (x y : T.Bounded O) :
    c ((T.volume O).gain x y) = T.v (x.val ⊔ y.val) - T.v x.val := by
  rw [Transport.Volume.gain,map_sub,const_volume,const_volume,sub_sub_sub_cancel_right]
  rfl

theorem const_test (x y : T.Bounded O) (a : ℝ) :
    c ((T.volume O).F x y a) = T.v (T.sh a x.val ⊔ y.val) - T.v (T.sh a x.val) :=
  T.const_gain O ((T.volume O).sh a x) y

theorem volume_strictMono (hv : StrictMono T.v) : StrictMono (T.volume O).v := by
  intro x y h
  apply lt_of_not_ge
  intro hg
  have he := (Asymptotic.const_le (L : Filter α) _ _).mpr hg
  rw [const_volume,const_volume,sub_le_sub_iff_right] at he
  exact (hv h).not_ge he

theorem gain_eq_zero (hv : StrictMono T.v) (x y : T.Bounded O) :
    (T.volume O).gain x y = 0 ↔ y ≤ x := by
  rw [Transport.Volume.gain,sub_eq_zero]
  constructor
  · intro he
    by_contra hn
    have hlt : x < x ⊔ y := lt_of_le_of_ne le_sup_left fun h => hn (h ▸ le_sup_right)
    exact (T.volume_strictMono O hv hlt).ne' he
  intro h
  rw [sup_eq_left.mpr h]

end Shifted
end
end ZilberPink.Spectrum.Presentation
