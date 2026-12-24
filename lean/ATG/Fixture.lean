/-!
A small build fixture, not a claim from the manuscript. If two functions are
injective, their composition is injective: first cancel the outer function,
then cancel the inner one.
-/
namespace ATG.Fixture

def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ ⦃x y⦄, f x = f y → x = y

theorem injective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : Injective f) (hg : Injective g) : Injective (fun x => g (f x)) := by
  intro x y h
  have inner : f x = f y := hg h
  exact hf inner

#print axioms injective_comp

end ATG.Fixture
