# ProReq
Manufacturing Process Requirement Modeling Program


One shared set of requirements that you can create, view and edit as a table, a diagram or a document. A change in one view shows up in the other two.

## Data model

- `reqs/<id>`: `key`, `title`, `text`, `type` (section, user, functional, design, test), `status`, `priority`, `verification`, `parent`, `order`, `x`, `y`, `updated`
- `links/<id>`: `from`, `to`, `kind` (satisfies, verifies, derives, relates), read as "from *kind* to"

`parent` and `order` give the outline, which sets the document numbering, the table order and the diagram tree. `x` and `y` are the diagram positions. When they're empty, the diagram lays the item out automatically.

## Files

- `index.html`: the page shell
- `style.css`: styles
- `app.js`: the store, saving, and the table, diagram and document views

Data is saved to the Claude artifact database when the app runs as a Claude artifact. Anywhere else it is saved in the browser's localStorage.
